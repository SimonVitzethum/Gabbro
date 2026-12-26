//! Whole programs of examples/language on a hosted platform: the open channel (13.1), policy only in the program file,
//! the roles of the hosted system (12.5).
use super::Report;
use crate::base::doc::Doc;
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::sem::Refusal;
use std::collections::{BTreeMap, BTreeSet};

type Programs = BTreeMap<String, String>;
type Found = Vec<(String, Name, String)>;

const CLOCKS: [&str; 2] = ["clock_frequency", "instruction_time"];
/// What makes a program handle secrets.
const LABELS: &str = r"\bsecret\[|random\.(next|fill)|read_secret|exchange_begin|crypto\.(sealer|opener|key|session_secret|exchange)\b|level: \.secret";
/// A role of the hosted system, and what a program holds that needs it.
const ROLES: [(&str, &str); 11] = [
    ("start_thread", r"on worker\(|: workers\("),
    ("end_thread", r"on worker\(|: workers\("),
    ("sleep", r"locked\[|wait_while|on worker\(|on task|sleep_until"),
    ("wake", r"locked\[|wait_while|on worker\(|on task"),
    ("clock", r"time\.(now|within|limit)|until:"),
    ("date", r"time\.date"),
    ("random", r"random\.|exchange_begin"),
    ("end_program", r"on start"),
    ("start_program", r"host\.start\("),
    ("clear_program", r"host\.start\("),
    ("processors", r"cpu\.available|: workers\((?![^;]*count:)"),
];

fn stripped(t: &str) -> String {
    let t = rx(r"//.*").replace(t, |_| String::new());
    rx(r#""(\\.|[^"\\])*""#).replace(&t, |_| "\"\"".into())
}

/// The modules that a text uses; those of a hosted system stand for the interfaces they fill.
fn uses(t: &str, all: &Programs) -> BTreeSet<String> {
    let filled = |n: &str| match n {
        "std.files" => "std.linux.files".into(),
        "std.sockets" => "std.linux.sockets".into(),
        "std.ready" => "std.linux.ready".into(),
        "std.pipes" => "std.linux.pipes".into(),
        "std.programs" => "std.linux.programs".into(),
        n => n.to_string(),
    };
    let mut r = BTreeSet::new();
    for u in rx(r"(?m)^\s*(?:pub )?use ([^;]+);").all(t) {
        for x in u.g(1).split(',') {
            let mut x = x.trim().split(" as ").next().unwrap();
            if x.starts_with("std.") {
                let names = if x.starts_with("std.linux.") { 3 } else { 2 };
                r.insert(filled(&x.split('.').take(names).collect::<Vec<_>>().join(".")));
                continue;
            }
            while !all.contains_key(x) && x.contains('.') {
                x = x.rsplit_once('.').unwrap().0;
            }
            r.insert(x.into());
        }
    }
    r
}

/// What the description of a platform says.
struct Platform {
    text: String,
    /// The role and the calls that fill it.
    library: BTreeMap<String, Vec<String>>,
    /// Clocks that the platform can close.
    shut: Vec<&'static str>,
}

impl Platform {
    fn new(t: &str) -> Platform {
        let library = rx(r"(?s)library: library_calls\((.*?)\)").cap(t).map_or("", |c| c.g(1));
        let library = rx(r#"(?s)(\w+): ("[^"]+"|\[.*?\])"#).all(library.split("quota:").next().unwrap());
        let named = |s: &str| rx(r#""([^"]+)""#).all(s).iter().map(|c| c.g(1).to_string()).collect();
        let library = library.iter().map(|c| (c.g(1).into(), named(c.g(2)))).collect();
        let text = rx(r"//.*").replace(t, |_| String::new());
        let closes = |c: &&str| rx(&format!(r"\.(closed|closable)\(\.{c}\)")).is(&text);
        let shut = CLOCKS.into_iter().filter(closes).collect();
        Platform { text, library, shut }
    }
    fn check(&self, found: &mut Found) {
        let calls = rx(r#"call\(name: "(\w+)""#).all(&self.text);
        let calls: BTreeSet<&str> = calls.iter().map(|c| c.g(1)).collect();
        let calls_of = self.library.iter().flat_map(|(r, c)| c.iter().map(move |c| (r, c)));
        for (role, call) in calls_of.filter(|l| !calls.contains(l.1.as_str())) {
            found.push(("platform".into(), "role-unfilled", format!("{role}: {call} is no call")));
        }
        for c in rx(r#"(?s)call\(name: "(\w+)".*?arguments: \[(.*?)\]\)"#).all(&self.text) {
            let raw = rx(r"\.(stack|cleared|word|until(?!\(at:)|time|program|started|file|folder|arguments|variables|signal|handle|place|places|zeros)\b").is(c.g(2));
            if raw && !self.library.values().flatten().any(|n| n == c.g(1)) {
                found.push(("platform".into(), "outside-type", c.g(1).into()));
            }
        }
    }
}

fn check(all: &Programs, platform: &str) -> Found {
    let (p, mut found) = (Platform::new(platform), vec![]);
    p.check(&mut found);
    for (n, t) in all {
        let t = stripped(t);
        if rx(r"\bon start\b").is(&t) {
            program(all, &p, n, &t, &mut found);
        } else if t.contains(": policy(") {
            found.push((n.clone(), "declaration-argument", "policy outside the program file".into()));
        }
    }
    found
}

fn program(all: &Programs, p: &Platform, n: &str, own: &str, found: &mut Found) {
    let mut say = |name: Name, text: &str| found.push((n.into(), name, text.into()));
    let (mut seen, mut todo) = (BTreeSet::from([n.to_string()]), vec![n.to_string()]);
    while let Some(x) = todo.pop() {
        let next = all.get(&x).map_or(BTreeSet::new(), |t| uses(t, all));
        todo.extend(next.into_iter().filter(|u| seen.insert(u.clone())));
    }
    let texts: Vec<(&String, String)> = seen.iter().filter_map(|x| Some((x, stripped(all.get(x)?)))).collect();
    let channel = rx(r"open_channel: ([^,)]*)").cap(own).map_or("", |c| c.g(1));
    if !channel.is_empty() && rx(r"\.\w+").full(channel).is_none() {
        say("declaration-argument", "open_channel");
    }
    let opened: Vec<&str> = rx(r"\.(\w+)").all(channel).iter().map(|c| c.g(1)).collect();
    opened.iter().filter(|c| !CLOCKS.contains(c)).for_each(|c| say("name-unknown", c));
    // Who measures the time of instructions needs no other clock.
    let time = opened.contains(&"instruction_time");
    for c in texts.iter().flat_map(|t| rx(r"needs \.closed\(\.(\w+)\)").all(&t.1)) {
        let c = c.g(1);
        let useless = c == "clock_frequency" && time && !p.shut.contains(&"instruction_time");
        if !p.shut.contains(&c) || useless {
            say("capability-missing", c);
        }
    }
    let secret = texts.iter().any(|t| !t.0.starts_with("std.linux.") && rx(LABELS).is(&t.1));
    let unstated = |c: &&str| !p.shut.contains(c) && !opened.contains(c) && !time;
    let unstated: Vec<&str> = CLOCKS.into_iter().filter(unstated).collect();
    if secret && !unstated.is_empty() {
        say("policy-missing", &unstated.join(" "));
    }
    let whole: String = texts.into_iter().map(|t| t.1).collect();
    let bare = whole.contains("cpu.") && whole.contains("on arrival") || whole.contains("on interrupt");
    for (role, needs) in ROLES.iter().filter(|_| !bare) {
        if !p.library.contains_key(*role) && rx(needs).is(&whole) {
            say("role-unfilled", role);
        }
    }
}

pub fn run(doc: &Doc) -> Report {
    let module = |p: &String| p.strip_prefix("examples/language/").unwrap_or(p).trim_end_matches(".gab").replace('/', ".");
    let all: Programs = doc.files.iter().map(|(p, t)| (module(p), t.clone())).collect();
    let mut r = Report::new("prog");
    let hosted: Vec<&String> = all.keys().filter(|n| n.starts_with("platform.linux_")).collect();
    for n in &hosted {
        for (of, name, text) in check(&all, &all[*n]) {
            let text = format!("{of} on {n}: {text}");
            r.refusals.push(Refusal { file: "examples", line: 0, name, text, site: 0 });
        }
    }
    for (n, t) in all.iter().filter(|a| !a.0.starts_with("std.") && !a.0.starts_with("platform.") && a.1.contains("std.linux.")) {
        if rx(r"(?m)^\s*(pub )?use [^;]*std\.linux\.").is(t) {
            r.refusals.push(Refusal { file: "examples", line: 0, name: "access-private", text: n.clone(), site: 0 });
        }
    }
    let (n, missed) = tests(&all);
    for text in &missed {
        r.refusals.push(Refusal { file: "tests", line: 0, name: "test-missed", text: text.clone(), site: 0 });
    }
    r.summary = format!("{} platforms, {} of {n} tests as the text says", hosted.len(), n - missed.len());
    r
}

/// Changed programs and platforms, each with the refusal that the text gives it.
fn tests(all: &Programs) -> (usize, Vec<String>) {
    let (client, platform) = (all["net.client"].clone(), all["platform.linux_x86_64"].clone());
    let line = rx(r"declare rules: policy.*\n").cap(&client).expect("the policy of the client").g(0).to_string();
    let mut tests: Vec<(Option<Name>, String, Option<String>, String)> = vec![];
    let mut t = |want: Option<Name>, module: &str, changed: Option<String>, platform: String| {
        tests.push((want, module.into(), changed, platform));
    };
    let clock = |to: &str| platform.replace(".monotonic_clock", to);
    let frequency = client.replace(".instruction_time", ".clock_frequency");
    let silent = client.replace(&line, "");
    let closed = ".closed(.instruction_time), .closed(.clock_frequency)";
    t(Some("policy-missing"), "net.client", Some(silent.clone()), platform.clone());
    t(Some("policy-missing"), "net.client", Some(frequency.clone()), platform.clone());
    t(None, "net.client", Some(frequency), clock(".closable(.instruction_time)"));
    t(Some("policy-missing"), "net.client", Some(silent.clone()), clock(".closable(.instruction_time)"));
    t(None, "net.client", Some(silent), clock(closed));
    let needs = client.replace(&line, &format!("{line}needs .closed(.clock_frequency);\n"));
    t(Some("capability-missing"), "net.client", Some(needs), platform.clone());
    let handshake = format!("{}{line}", all["net.handshake"]);
    t(Some("declaration-argument"), "net.handshake", Some(handshake), platform.clone());
    let several = client.replace("open_channel: .instruction_time", "open_channel: [.clock_frequency]");
    t(Some("declaration-argument"), "net.client", Some(several), platform.clone());
    t(Some("name-unknown"), "net.client", Some(client.replace(".instruction_time", ".cache")), platform.clone());
    for (role, _) in ROLES.iter().filter(|r| r.0 != "date") {
        let entry = rx(&format!(r#"\b{role}: (?:"\w+"|\[[^\]]*\]),?"#)).cap(&platform).map_or("", |c| c.g(0)).to_string();
        t(Some("role-unfilled"), "", None, platform.replacen(&entry, "", 1));
    }
    let undated = platform.replace(r#"date: "date","#, "");
    let undated = rx(r#" *call\(name: "date".*?\n"#).replace(&undated, |_| String::new());
    t(None, "", None, undated);
    t(Some("role-unfilled"), "", None, platform.replace(r#"name: "futex_wake""#, r#"name: "x""#));
    let dup = "]),\n        call(name: \"dup\"";
    let word = platform.replace(&format!("arguments: [.number{dup}"), &format!("arguments: [.word{dup}"));
    t(Some("outside-type"), "", None, word);
    let mut missed = vec![];
    for (i, (want, module, changed, platform)) in tests.iter().enumerate() {
        let mut programs = all.clone();
        changed.iter().for_each(|c| {
            programs.insert(module.clone(), c.clone());
        });
        let got: BTreeSet<Name> = check(&programs, platform).into_iter().map(|f| f.1).collect();
        if want.map_or(!got.is_empty(), |w| !got.contains(w)) {
            missed.push(format!("test {i} wants {want:?}, got {got:?}"));
        }
    }
    (tests.len(), missed)
}

/// Refusals of whole programs that `tests` above shows and no mark announces.
pub const SHOWN: [&str; 2] = ["policy-missing", "declaration-argument"];
