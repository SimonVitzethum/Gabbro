//! A store on disk for the answers of the decision procedure, so a second run after a small change is fast.
//!
//! The unit is one job of `vc::one`: every condition of one function, a constant or a function used as
//! a value, decided from a fresh table of terms. A job is the unit because the search inside it makes
//! terms of its own, and whether it reaches its limit can turn on the order in which they were made;
//! skipping a whole job replays its rows exactly, and the next job starts with a fresh table either way.
//!
//! The key is a SHA-256 over a digest of this binary, of the grammar, of which job it is (by the
//! names of its declarations, not their places) and of the options of the run. Under one key stand
//! the runs of that job with their answers — and with the reads each run made of the typed program,
//! every one with the digest of what it found, nothing found included. A hit is taken only when
//! every read of the stored run, asked again of the program now, finds the same digest: the walk
//! reads the program only through accessors that write its reads down, so nothing it used can be
//! missing from the list, and a change the walk would have felt must change a digest. What a hit
//! returns is the rows of the job with their answers and steps, its notes and how many questions
//! it asked: all that the caller uses.
//!
//! A file has a version and a checksum on every entry; a broken, cut or foreign file is ignored,
//! entry by entry, and never trusted. Entries are written to a new file of their own and renamed
//! into place, so two runs at once do not hurt each other; the oldest files go when the store grows
//! past its bound. Reading is from one table that is safe to share between threads; the only lock
//! taken for a job is the short one on that table.

use super::{prog::Read as JobRead, run::Out, sha256::Sha256};
use crate::vc::fast::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex, RwLock};
use std::time::SystemTime;
use std::{fs, io::Read, io::Write, path::{Path, PathBuf}};

const MAGIC: &[u8; 8] = b"GABSTOR1";
const VERSION: u32 = 9;
/// The most stored runs kept under one key of a job: enough for the versions a working tree passes through.
const PER_KEY: usize = 8;
/// The most bytes of one answer.
const MAX_PAYLOAD: usize = 16 << 20;
/// Segments larger than this are not read: no segment of ours comes near it.
const MAX_SEGMENT: u64 = 256 << 20;
/// The whole store on disk does not pass this; the oldest segments go.
const CAP: u64 = 256 << 20;
/// New answers are written out once this many bytes are waiting.
const FLUSH_AT: usize = 4 << 20;

pub static HITS: AtomicUsize = AtomicUsize::new(0);
pub static MISSES: AtomicUsize = AtomicUsize::new(0);
/// Whether answers are taken from and given to the store. `GAB_NO_STORE=1` at the start turns it
/// off for good; the attack switches it within a run to compare the two ways.
static ENABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

pub fn enabled() -> bool {
    ENABLED.load(Relaxed)
}

pub fn set_enabled(on: bool) {
    ENABLED.store(on, Relaxed);
}

fn put_u32(out: &mut Vec<u8>, x: u32) {
    out.extend(x.to_le_bytes());
}
fn put_u64(out: &mut Vec<u8>, x: u64) {
    out.extend(x.to_le_bytes());
}
fn put_name(out: &mut Vec<u8>, s: &str) {
    put_u32(out, s.len() as u32);
    out.extend(s.as_bytes());
}

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}
impl<'a> Reader<'a> {
    fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b, at: 0 }
    }
    fn left(&self) -> usize {
        self.b.len() - self.at
    }
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let s = self.b.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn text(&mut self) -> Option<String> {
        let n = self.u32()? as usize;
        let s = self.take(n)?;
        Some(std::str::from_utf8(s).ok()?.to_string())
    }
}

fn put_reads(out: &mut Vec<u8>, reads: &[JobRead]) {
    put_u32(out, reads.len() as u32);
    for r in reads {
        out.push(r.kind);
        put_u64(out, r.a);
        put_u64(out, r.b);
        put_name(out, &r.name);
        out.extend(r.digest);
    }
}

fn get_reads(r: &mut Reader) -> Option<Vec<JobRead>> {
    let n = r.u32()? as usize;
    if n > r.left() / 25 {
        return None;
    }
    let mut reads = Vec::with_capacity(n);
    for _ in 0..n {
        let kind = r.u8()?;
        let a = r.u64()?;
        let b = r.u64()?;
        let name = r.text()?;
        let mut digest = [0u8; 32];
        digest.copy_from_slice(r.take(32)?);
        reads.push(JobRead { kind, a, b, name, digest });
    }
    Some(reads)
}

fn out_tag(o: Out) -> u8 {
    match o {
        Out::Proved => 0,
        Out::Inferred => 1,
        Out::Refuted => 2,
        Out::Unknown => 3,
        Out::Form => 4,
        Out::Mixed => 5,
        Out::Large => 6,
        Out::Unmodelled => 7,
    }
}
fn out_of(t: u8) -> Option<Out> {
    Some(match t {
        0 => Out::Proved,
        1 => Out::Inferred,
        2 => Out::Refuted,
        3 => Out::Unknown,
        4 => Out::Form,
        5 => Out::Mixed,
        6 => Out::Large,
        7 => Out::Unmodelled,
        _ => return None,
    })
}

/// One row of a job: its place, its answer, its note and its steps.
pub struct JobRow {
    pub at: (String, i64, String, String, String),
    pub out: Out,
    pub note: String,
    pub steps: usize,
}

/// What one job answered, as its caller uses it, with the totals it added to the run.
pub struct Reply {
    pub questions: usize,
    pub asked: usize,
    pub most: usize,
    pub notes: Vec<String>,
    pub rows: Vec<JobRow>,
    /// Calls that keep their measure, as `Found::kept` carries them.
    pub kept: Vec<(String, i64, String, String)>,
    /// The template this job left for its callers, as bytes; none where the job left none.
    pub template: Option<Vec<u8>>,
    /// The proved facts of the job, as `Found::facts` carries them. Stored so a replayed
    /// answer hands the compiler the same facts as a fresh walk: what is not stored is
    /// lost on the second run, and the same program was compiled differently.
    pub facts: Vec<((String, i64, String, String, String), crate::pass::ProvedFact)>,
    /// The entry facts of the job, as `Found::entry` carries them (declaration, file,
    /// line, facts). Stored for the same reason; the aggregation intersects the sets
    /// of every walk, replayed ones included.
    pub entry: Vec<(usize, String, i64, Vec<crate::pass::Fact>)>,
}

fn put_fact(out: &mut Vec<u8>, f: &crate::pass::Fact) {
    use crate::pass::Fact::*;
    match f {
        Eq(a, b) => { out.push(0); put_name(out, a); put_name(out, b); }
        Le(a, b) => { out.push(1); put_name(out, a); put_name(out, b); }
        Lt(a, b) => { out.push(2); put_name(out, a); put_name(out, b); }
        Ne(a, b) => { out.push(3); put_name(out, a); put_name(out, b); }
        Multiple(a, b) => { out.push(4); put_name(out, a); put_name(out, b); }
        Holds(a) => { out.push(5); put_name(out, a); }
    }
}

fn get_fact(r: &mut Reader) -> Option<crate::pass::Fact> {
    use crate::pass::Fact::*;
    Some(match r.u8()? {
        0 => Eq(r.text()?, r.text()?),
        1 => Le(r.text()?, r.text()?),
        2 => Lt(r.text()?, r.text()?),
        3 => Ne(r.text()?, r.text()?),
        4 => Multiple(r.text()?, r.text()?),
        5 => Holds(r.text()?),
        _ => return None,
    })
}

fn put_reply(out: &mut Vec<u8>, r: &Reply) {
    put_u64(out, r.questions as u64);
    put_u64(out, r.asked as u64);
    put_u64(out, r.most as u64);
    put_u32(out, r.notes.len() as u32);
    for n in &r.notes {
        put_name(out, n);
    }
    put_u32(out, r.rows.len() as u32);
    for row in &r.rows {
        put_name(out, &row.at.0);
        put_u64(out, row.at.1 as u64);
        put_name(out, &row.at.2);
        put_name(out, &row.at.3);
        put_name(out, &row.at.4);
        out.push(out_tag(row.out));
        put_name(out, &row.note);
        put_u64(out, row.steps as u64);
    }
    put_u32(out, r.kept.len() as u32);
    for (file, line, from, to) in &r.kept {
        put_name(out, file);
        put_u64(out, *line as u64);
        put_name(out, from);
        put_name(out, to);
    }
    match &r.template {
        None => out.push(0),
        Some(t) => {
            out.push(1);
            put_u32(out, t.len() as u32);
            out.extend(t);
        }
    }
    put_u32(out, r.facts.len() as u32);
    for ((f0, l0, f2, f3, f4), pf) in &r.facts {
        put_name(out, f0);
        put_u64(out, *l0 as u64);
        put_name(out, f2);
        put_name(out, f3);
        put_name(out, f4);
        put_name(out, &pf.file);
        put_u64(out, pf.line as u64);
        put_u64(out, pf.decl as u64);
        put_name(out, &pf.kind);
        put_fact(out, &pf.fact);
    }
    put_u32(out, r.entry.len() as u32);
    for (d, file, line, fs) in &r.entry {
        put_u64(out, *d as u64);
        put_name(out, file);
        put_u64(out, *line as u64);
        put_u32(out, fs.len() as u32);
        for f in fs {
            put_fact(out, f);
        }
    }
}

fn get_reply(r: &mut Reader) -> Option<Reply> {
    let questions = r.u64()? as usize;
    let asked = r.u64()? as usize;
    let most = r.u64()? as usize;
    let nn = r.u32()? as usize;
    if nn > r.left() / 4 {
        return None;
    }
    let mut notes = Vec::with_capacity(nn);
    for _ in 0..nn {
        notes.push(r.text()?);
    }
    let nr = r.u32()? as usize;
    if nr > r.left() / 22 {
        return None;
    }
    let mut rows = Vec::with_capacity(nr);
    for _ in 0..nr {
        let file = r.text()?;
        let line = r.u64()? as i64;
        let what_fn = r.text()?;
        let kind = r.text()?;
        let what = r.text()?;
        let out = out_of(r.u8()?)?;
        let note = r.text()?;
        let steps = r.u64()? as usize;
        rows.push(JobRow { at: (file, line, what_fn, kind, what), out, note, steps });
    }
    let nk = r.u32()? as usize;
    if nk > r.left() / 22 {
        return None;
    }
    let mut kept = Vec::with_capacity(nk);
    for _ in 0..nk {
        let file = r.text()?;
        let line = r.u64()? as i64;
        let from = r.text()?;
        let to = r.text()?;
        kept.push((file, line, from, to));
    }
    let template = match r.u8()? {
        0 => None,
        1 => {
            let n = r.u32()? as usize;
            Some(r.take(n)?.to_vec())
        }
        _ => return None,
    };
    let nf = r.u32()? as usize;
    if nf > r.left() / 16 {
        return None;
    }
    let mut facts = Vec::with_capacity(nf);
    for _ in 0..nf {
        let at = (r.text()?, r.u64()? as i64, r.text()?, r.text()?, r.text()?);
        let pf = crate::pass::ProvedFact {
            file: r.text()?,
            line: r.u64()? as i64,
            decl: r.u64()? as usize,
            kind: r.text()?,
            fact: get_fact(r)?,
        };
        facts.push((at, pf));
    }
    let ne = r.u32()? as usize;
    if ne > r.left() / 16 {
        return None;
    }
    let mut entry = Vec::with_capacity(ne);
    for _ in 0..ne {
        let d = r.u64()? as usize;
        let file = r.text()?;
        let line = r.u64()? as i64;
        let n = r.u32()? as usize;
        if n > r.left() / 4 {
            return None;
        }
        let mut fs = Vec::with_capacity(n);
        for _ in 0..n {
            fs.push(get_fact(r)?);
        }
        entry.push((d, file, line, fs));
    }
    if r.left() != 0 {
        return None;
    }
    Some(Reply { questions, asked, most, notes, rows, kept, template, facts, entry })
}

/// One segment file on disk and what it holds.
struct Seg {
    path: PathBuf,
    size: u64,
    when: SystemTime,
}

fn segments(dir: &Path) -> Vec<Seg> {
    let mut out = vec![];
    let Ok(rd) = fs::read_dir(dir) else { return out };
    for e in rd.flatten() {
        let name = e.file_name();
        let name = name.to_str().unwrap_or("");
        if !name.starts_with("seg-") || !name.ends_with(".bin") {
            continue;
        }
        let Ok(md) = e.metadata() else { continue };
        out.push(Seg { path: e.path(), size: md.len(), when: md.modified().unwrap_or(SystemTime::UNIX_EPOCH) });
    }
    out.sort_by_key(|s| s.when);
    out
}

fn keep_entry(map: &mut HashMap<[u8; 32], Vec<Arc<Vec<u8>>>>, key: [u8; 32], blob: Arc<Vec<u8>>) {
    let v = map.entry(key).or_default();
    if v.contains(&blob) {
        return;
    }
    if v.len() >= PER_KEY {
        v.remove(0);
    }
    v.push(blob);
}

fn parse_segment(bytes: &[u8], digest: &[u8; 32], into: &mut HashMap<[u8; 32], Vec<Arc<Vec<u8>>>>) {
    if bytes.len() < 44 || &bytes[..8] != MAGIC {
        return;
    }
    if u32::from_le_bytes(bytes[8..12].try_into().unwrap()) != VERSION {
        return;
    }
    if &bytes[12..44] != digest.as_slice() {
        return;
    }
    let mut at = 44usize;
    while at + 36 <= bytes.len() {
        let plen = u32::from_le_bytes(bytes[at + 32..at + 36].try_into().unwrap()) as usize;
        if plen > MAX_PAYLOAD {
            return;
        }
        let Some(end) = at.checked_add(36).and_then(|x| x.checked_add(plen)) else { return };
        if end + 32 > bytes.len() {
            return;
        }
        let mut key = [0u8; 32];
        key.copy_from_slice(&bytes[at..at + 32]);
        let mut blob = Vec::with_capacity(plen + 32);
        blob.extend(&bytes[at + 36..end + 32]);
        keep_entry(into, key, Arc::new(blob));
        at = end + 32;
    }
}

pub struct Store {
    dir: PathBuf,
    digest: [u8; 32],
    entries: RwLock<HashMap<[u8; 32], Vec<Arc<Vec<u8>>>>>,
    dirty: Mutex<Vec<([u8; 32], Arc<Vec<u8>>)>>,
    dirty_bytes: AtomicUsize,
    total: AtomicU64,
    counter: AtomicU64,
    on_disk: bool,
}

impl Store {
    /// The store of `dir` for this digest of the binary: the segments there are read, the dead
    /// and the oldest past the bound are dropped. Nothing here can fail the run.
    pub fn open(dir: PathBuf, digest: [u8; 32]) -> Store {
        let on_disk = fs::create_dir_all(&dir).is_ok();
        let mut segs = if on_disk { segments(&dir) } else { vec![] };
        if on_disk {
            // Temporary files of runs that did not finish: drop what is older than an hour.
            if let Ok(rd) = fs::read_dir(&dir) {
                for e in rd.flatten() {
                    let name = e.file_name();
                    if !name.to_str().unwrap_or("").starts_with("tmp-") {
                        continue;
                    }
                    let old = e.metadata().and_then(|m| m.modified()).is_ok_and(|w| w.elapsed().is_ok_and(|d| d.as_secs() > 3600));
                    if old {
                        let _ = fs::remove_file(e.path());
                    }
                }
            }
            let mut total: u64 = segs.iter().map(|s| s.size).sum();
            while total > CAP {
                let Some(old) = segs.first() else { break };
                total -= old.size.min(total);
                let _ = fs::remove_file(&old.path);
                segs.remove(0);
            }
        }
        let mut map: HashMap<[u8; 32], Vec<Arc<Vec<u8>>>> = HashMap::default();
        let mut total = 0u64;
        for s in &segs {
            total += s.size;
            if s.size > MAX_SEGMENT {
                continue;
            }
            // Segments of another binary are skipped by their header alone: after
            // a rebuild most of the store on disk is foreign, and reading it all
            // on every start would tax every run for answers it cannot replay.
            let ours = fs::File::open(&s.path).and_then(|mut f| {
                use std::io::Read;
                let mut head = [0u8; 44];
                (&mut f).take(44).read_exact(&mut head)?;
                Ok(&head[..8] == MAGIC && u32::from_le_bytes(head[8..12].try_into().unwrap()) == VERSION && &head[12..44] == digest.as_slice())
            });
            if !matches!(ours, Ok(true)) {
                continue;
            }
            if let Ok(bytes) = fs::read(&s.path) {
                parse_segment(&bytes, &digest, &mut map);
            }
        }
        Store {
            dir,
            digest,
            entries: RwLock::new(map),
            dirty: Mutex::new(vec![]),
            dirty_bytes: AtomicUsize::new(0),
            total: AtomicU64::new(total),
            counter: AtomicU64::new(0),
            on_disk,
        }
    }

    /// The key of one job: this binary, the grammar, what the job depends on, these options.
    pub fn job_key(&self, grammar: &[u8; 32], material: &[u8], limit: usize, verbose: bool, join: bool, steps: bool) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"gab-store-job-v1");
        h.update(&self.digest);
        h.update(grammar);
        h.update(&(limit as u64).to_le_bytes());
        h.update(&[u8::from(verbose), u8::from(join), u8::from(steps)]);
        h.update(material);
        h.finish()
    }

    /// The stored runs of this key with their reads, each checked against its checksum;
    /// a damaged entry is dropped, the sound ones stay.
    pub fn get_all(&self, key: &[u8; 32]) -> Vec<(Vec<JobRead>, Reply)> {
        let blobs: Vec<Arc<Vec<u8>>> = match self.entries.read().ok().and_then(|m| m.get(key).cloned()) {
            Some(v) => v,
            None => return vec![],
        };
        let mut out = vec![];
        let mut bad = false;
        for blob in &blobs {
            if blob.len() < 32 {
                bad = true;
                continue;
            }
            let (payload, cksum) = blob.split_at(blob.len() - 32);
            let mut h = Sha256::new();
            h.update(key);
            h.update(&(payload.len() as u32).to_le_bytes());
            h.update(payload);
            if h.finish().as_slice() != cksum {
                bad = true;
                continue;
            }
            let mut r = Reader::new(payload);
            match (get_reads(&mut r), get_reply(&mut r)) {
                (Some(reads), Some(reply)) if r.left() == 0 => out.push((reads, reply)),
                _ => bad = true,
            }
        }
        if bad {
            if let Ok(mut m) = self.entries.write() {
                if let Some(v) = m.get_mut(key) {
                    v.retain(|b| {
                        !(b.len() < 32 || {
                            let (payload, cksum) = b.split_at(b.len() - 32);
                            let mut h = Sha256::new();
                            h.update(key);
                            h.update(&(payload.len() as u32).to_le_bytes());
                            h.update(payload);
                            h.finish().as_slice() != cksum
                        })
                    });
                    if v.is_empty() {
                        m.remove(key);
                    }
                }
            }
        }
        out
    }

    /// Keeps this run and its reads for its key, if that run is not kept yet, and writes
    /// segments out as they fill.
    pub fn put(&self, key: &[u8; 32], reads: &[JobRead], reply: &Reply) {
        let mut payload = vec![];
        put_reads(&mut payload, reads);
        put_reply(&mut payload, reply);
        if payload.len() > MAX_PAYLOAD {
            return;
        }
        let mut h = Sha256::new();
        h.update(key);
        h.update(&(payload.len() as u32).to_le_bytes());
        h.update(&payload);
        let mut blob = payload;
        blob.extend(h.finish());
        let blob = Arc::new(blob);
        let fresh = {
            let Ok(mut m) = self.entries.write() else { return };
            let v = m.entry(*key).or_default();
            if v.contains(&blob) {
                false
            } else {
                if v.len() >= PER_KEY {
                    v.remove(0);
                }
                v.push(blob.clone());
                true
            }
        };
        if fresh {
            let n = blob.len();
            if let Ok(mut d) = self.dirty.lock() {
                d.push((*key, blob));
            }
            if self.dirty_bytes.fetch_add(n, Relaxed) + n >= FLUSH_AT {
                self.flush();
            }
        }
    }

    /// Writes the waiting answers as one new segment, by rename, and drops the oldest past the bound.
    pub fn flush(&self) {
        let batch: Vec<([u8; 32], Arc<Vec<u8>>)> = {
            let Ok(mut d) = self.dirty.lock() else { return };
            self.dirty_bytes.store(0, Relaxed);
            std::mem::take(&mut *d)
        };
        if batch.is_empty() || !self.on_disk {
            return;
        }
        let mut seg = vec![];
        seg.extend(MAGIC);
        seg.extend(VERSION.to_le_bytes());
        seg.extend(self.digest);
        for (key, blob) in &batch {
            let (payload, cksum) = blob.split_at(blob.len() - 32);
            seg.extend(key);
            seg.extend((payload.len() as u32).to_le_bytes());
            seg.extend(payload);
            seg.extend(cksum);
        }
        let pid = std::process::id();
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64);
        let n = self.counter.fetch_add(1, Relaxed);
        let tmp = self.dir.join(format!("tmp-{pid}-{now}-{n}"));
        let mut f = match fs::OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(f) => f,
            Err(_) => return,
        };
        if f.write_all(&seg).is_err() {
            drop(f);
            let _ = fs::remove_file(&tmp);
            return;
        }
        drop(f);
        let name = self.dir.join(format!("seg-{pid}-{now}-{n}.bin"));
        if fs::rename(&tmp, &name).is_err() {
            let _ = fs::remove_file(&tmp);
            return;
        }
        self.total.fetch_add(seg.len() as u64, Relaxed);
        let mut total = self.total.load(Relaxed);
        let mut segs = segments(&self.dir);
        segs.retain(|s| s.path != name);
        segs.sort_by_key(|s| s.when);
        for s in segs {
            if total <= CAP {
                break;
            }
            if fs::remove_file(&s.path).is_ok() {
                total -= s.size.min(total);
            }
        }
        self.total.store(total, Relaxed);
    }
}

/// The digest of one text: the grammar of the document, or all the text of one module.
pub fn text_key(text: &str) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"gab-store-text-v1");
    h.update(&(text.len() as u64).to_le_bytes());
    h.update(text.as_bytes());
    h.finish()
}

fn exe_digest() -> Option<[u8; 32]> {
    // The binary itself, by its length, its place and its stamps, and by its first and last megabytes:
    // a rebuild changes the stamps (and the edges), so a store of another binary is never read, and no
    // run hashes the whole binary to learn what the stamps already say.
    use std::io::{Read, Seek, SeekFrom};
    use std::os::unix::fs::MetadataExt;
    let exe = std::env::current_exe().ok()?;
    let md = fs::metadata(&exe).ok()?;
    let mut f = fs::File::open(&exe).ok()?;
    let mut h = Sha256::new();
    h.update(b"gab-store-exe-v2");
    for v in [md.len(), md.dev(), md.ino(), md.mtime() as u64, md.mtime_nsec() as u64, md.ctime() as u64, md.ctime_nsec() as u64] {
        h.update(&v.to_le_bytes());
    }
    let edge = 1u64 << 20;
    let mut buf = vec![0u8; edge.min(md.len()) as usize];
    let mut read_edge = |f: &mut fs::File, buf: &mut [u8]| {
        let mut at = 0usize;
        while at < buf.len() {
            match f.read(&mut buf[at..]) {
                Ok(0) => break,
                Ok(n) => at += n,
                Err(_) => return 0,
            }
        }
        at
    };
    let got = read_edge(&mut f, &mut buf);
    h.update(&buf[..got]);
    if md.len() > edge {
        f.seek(SeekFrom::Start(md.len() - buf.len() as u64)).ok()?;
        let got = read_edge(&mut f, &mut buf);
        h.update(&buf[..got]);
    }
    Some(h.finish())
}

static GLOBAL: std::sync::OnceLock<Option<Arc<Store>>> = std::sync::OnceLock::new();

/// The store of this process, beside the binary: `target/store` of the folder that holds it,
/// or `GAB_STORE_DIR` where that is set. Off when `GAB_NO_STORE` is 1 at the start, or when the
/// digest of the binary cannot be read; `set_enabled` switches a store that is there.
pub fn global() -> Option<Arc<Store>> {
    GLOBAL
        .get_or_init(|| {
            if std::env::var("GAB_NO_STORE").is_ok_and(|v| v == "1") {
                ENABLED.store(false, Relaxed);
                return None;
            }
            let dir = match std::env::var("GAB_STORE_DIR") {
                Ok(d) if !d.is_empty() => PathBuf::from(d),
                _ => {
                    let exe = std::env::current_exe().ok()?;
                    exe.parent()?.parent()?.join("store")
                }
            };
            Some(Arc::new(Store::open(dir, exe_digest()?)))
        })
        .clone()
}

/// Writes out what is waiting; called once at the end of a run.
pub fn flush_global() {
    if let Some(s) = global() {
        s.flush();
        if std::env::var_os("GAB_STORE_STATS").is_some() {
            let n = s.entries.read().map_or(0, |m| m.len());
            eprintln!(
                "store: {} hits, {} misses, {n} entries",
                HITS.load(Relaxed),
                MISSES.load(Relaxed)
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_dir(name: &str) -> PathBuf {
        static N: AtomicUsize = AtomicUsize::new(0);
        let d = std::env::temp_dir().join(format!("gab-store-{name}-{}-{}", std::process::id(), N.fetch_add(1, Relaxed)));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }
    fn reply(questions: usize) -> Reply {
        Reply {
            questions,
            asked: 3,
            most: 9,
            notes: vec!["conditions 000003 f".into()],
            rows: vec![JobRow {
                at: ("SYNTAX".into(), 12, "f".into(), "assert".into(), "x <= 3".into()),
                out: Out::Proved,
                note: String::new(),
                steps: 40,
            }],
            kept: vec![("SYNTAX".into(), 9, "f".into(), "g".into())],
            template: Some(vec![1, 2, 3]),
            facts: vec![(
                ("SYNTAX".into(), 12, "f".into(), "assert".into(), "x <= 3".into()),
                crate::pass::ProvedFact { file: "SYNTAX".into(), line: 12, decl: 4, kind: "assert".into(), fact: crate::pass::Fact::Le("x".into(), "3".into()) },
            )],
            entry: vec![(4, "SYNTAX".into(), 1, vec![crate::pass::Fact::Holds("x".into()), crate::pass::Fact::Lt("x".into(), "9".into())])],
        }
    }
    fn key(s: &Store, doc: &str, limit: usize) -> [u8; 32] {
        let mut material = text_key(doc).to_vec();
        material.extend(b"fn f");
        s.job_key(&text_key("grammar"), &material, limit, false, true, false)
    }

    /// Another limit, or another text — a bound of a variable changed in it: no hit.
    #[test]
    fn changed_question_misses() {
        let dir = test_dir("changed");
        let s = Store::open(dir.clone(), [9; 32]);
        let k = key(&s, "doc <= 5", 1000);
        s.put(&k, &[], &reply(7));
        assert_eq!(s.get_all(&k).into_iter().next().map(|(_, r)| r.questions), Some(7));
        let other_limit = key(&s, "doc <= 5", 1001);
        assert_ne!(k, other_limit);
        assert!(s.get_all(&other_limit).is_empty());
        let other_bound = key(&s, "doc <= 6", 1000);
        assert_ne!(k, other_bound);
        assert!(s.get_all(&other_bound).is_empty());
        let _ = fs::remove_dir_all(&dir);
    }

    /// A torn, cut or foreign file is ignored; the sound entries of the others still answer.
    #[test]
    fn damaged_files_are_ignored() {
        let dir = test_dir("damaged");
        let s = Store::open(dir.clone(), [4; 32]);
        let k1 = key(&s, "one", 1000);
        let k2 = key(&s, "two", 1000);
        s.put(&k1, &[], &reply(7));
        s.put(&k2, &[], &reply(9));
        s.flush();
        // Foreign files, and one of another binary.
        fs::write(dir.join("seg-junk.bin"), b"not a store").unwrap();
        let fdir = test_dir("foreignsrc");
        let foreign = Store::open(fdir.clone(), [8; 32]);
        let kf = key(&foreign, "one", 1000);
        foreign.put(&kf, &[], &reply(3));
        foreign.flush();
        for seg in segments(&fdir) {
            let bytes = fs::read(&seg.path).unwrap();
            fs::write(dir.join("seg-foreign.bin"), bytes).unwrap();
        }
        // Damage the last entry of our own segment.
        let own = segments(&dir).into_iter().find(|x| x.path.file_name().unwrap().to_str().unwrap().starts_with(&format!("seg-{}", std::process::id()))).unwrap();
        let mut bytes = fs::read(&own.path).unwrap();
        let at = bytes.len() - 10;
        bytes[at] ^= 0xff;
        fs::write(&own.path, &bytes).unwrap();
        let s2 = Store::open(dir.clone(), [4; 32]);
        assert_eq!(s2.get_all(&key(&s2, "one", 1000)).into_iter().next().map(|(_, r)| r.questions), Some(7));
        assert!(s2.get_all(&key(&s2, "two", 1000)).is_empty());
        assert!(s2.get_all(&kf).is_empty());
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&fdir);
    }

    /// The same answer comes back off the disk, field for field.
    #[test]
    fn same_answer_with_and_without() {
        let dir = test_dir("same");
        let s = Store::open(dir.clone(), [3; 32]);
        let k = key(&s, "doc", 1000);
        let want = Reply {
            questions: 11,
            asked: 17,
            most: 6255,
            notes: vec!["conditions 000002 g".into(), "dead g SYNTAX [3] of 4".into()],
            rows: vec![
                JobRow { at: ("SYNTAX".into(), 3, "g".into(), "range".into(), "x".into()), out: Out::Refuted, note: "n".into(), steps: 5 },
                JobRow { at: ("a.gab".into(), 9, "g".into(), "index".into(), "y[0]".into()), out: Out::Unknown, note: String::new(), steps: 10_000_100 },
            ],
            kept: vec![("a.gab".into(), 4, "g".into(), "h".into())],
            template: Some(vec![9, 8, 7, 6]),
            facts: vec![],
            entry: vec![],
        };
        let reads = vec![JobRead { kind: 2, a: 4, b: 0, name: "absent".into(), digest: [7; 32] }];
        s.put(&k, &reads, &want);
        s.flush();
        let s2 = Store::open(dir.clone(), [3; 32]);
        let all = s2.get_all(&k);
        assert_eq!(all.len(), 1);
        assert_eq!(all[0].0, reads);
        let got = &all[0].1;
        assert_eq!(got.questions, want.questions);
        assert_eq!((got.asked, got.most), (want.asked, want.most));
        assert_eq!(got.notes, want.notes);
        assert_eq!(got.kept, want.kept);
        assert_eq!(got.template, want.template);
        assert_eq!(got.rows.len(), want.rows.len());
        for (a, b) in got.rows.iter().zip(want.rows.iter()) {
            assert_eq!(a.at, b.at);
            assert_eq!(a.out, b.out);
            assert_eq!(a.note, b.note);
            assert_eq!(a.steps, b.steps);
        }
        let _ = fs::remove_dir_all(&dir);
    }

    /// Two runs of one job under one key keep their answers and their reads apart.
    #[test]
    fn two_runs_under_one_key() {
        let dir = test_dir("two");
        let s = Store::open(dir.clone(), [5; 32]);
        let k = key(&s, "doc", 1000);
        let read_a = vec![JobRead { kind: 0, a: 1, b: 0, name: String::new(), digest: [1; 32] }];
        let read_b = vec![JobRead { kind: 0, a: 2, b: 0, name: String::new(), digest: [2; 32] }];
        s.put(&k, &read_a, &reply(7));
        s.put(&k, &read_b, &reply(9));
        s.put(&k, &read_a, &reply(7));
        s.flush();
        let s2 = Store::open(dir.clone(), [5; 32]);
        let all = s2.get_all(&k);
        assert_eq!(all.len(), 2);
        assert!(all.iter().any(|(r, q)| *r == read_a && q.questions == 7));
        assert!(all.iter().any(|(r, q)| *r == read_b && q.questions == 9));
        let _ = fs::remove_dir_all(&dir);
    }

    /// A segment cut in the middle gives up the entry it cuts; one of another binary
    /// gives up all of them; a flipped byte drops its entry alone.
    #[test]
    fn cut_foreign_and_altered_are_dropped() {
        let dir = test_dir("cut");
        let s = Store::open(dir.clone(), [6; 32]);
        let k = key(&s, "doc", 1000);
        s.put(&k, &[], &reply(7));
        s.flush();
        let own = segments(&dir).into_iter().next().expect("a segment").path;
        let bytes = fs::read(&own).unwrap();
        // Cut off in the middle of the entry: only the cut copy stands in its folder.
        let cdir = test_dir("cutonly");
        fs::write(cdir.join("seg-cut.bin"), &bytes[..bytes.len() / 2]).unwrap();
        let cut = Store::open(cdir.clone(), [6; 32]);
        assert!(cut.get_all(&k).is_empty());
        // Of another binary: the header digest does not match.
        let other = Store::open(dir.clone(), [7; 32]);
        assert!(other.get_all(&k).is_empty());
        // Altered: one payload byte flipped, the entry's checksum refuses it.
        let adir = test_dir("alteredonly");
        let mut altered = bytes.clone();
        altered[50] ^= 0xff;
        fs::write(adir.join("seg-altered.bin"), &altered).unwrap();
        let s2 = Store::open(adir.clone(), [6; 32]);
        assert!(s2.get_all(&k).is_empty());
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&cdir);
        let _ = fs::remove_dir_all(&adir);
    }
}
