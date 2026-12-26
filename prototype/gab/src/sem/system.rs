//! What a system does with each argument of a call, from the platform descriptions.
use super::ty::{Fields, T};
use crate::base::doc::read;
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const FOLDER: &str = "examples/language/platform/";

pub struct System {
    calls: HashMap<Name, Vec<String>>,
    /// Calls that give memory, with the layout by which the system finds addresses in it.
    gives: HashMap<Name, Option<String>>,
    /// Calls that no system waits in.
    pub at_once: BTreeSet<Name>,
}

impl System {
    pub fn new(all_text: &str) -> System {
        let [x86, arm] = ["linux_x86_64", "linux_aarch64"].map(|f| read(format!("{FOLDER}{f}.gab")));
        let quick = |t: &str| -> BTreeSet<Name> {
            let c = rx(r#"call\(name: "(\w+)", number: \d+, waits: false"#);
            c.all(t).iter().map(|c| name(c.g(1))).collect()
        };
        let form = rx(r#"call\(name: "(\w+)", number: \d+,(?: waits: false,)?\s*arguments: \["#);
        let mut calls = HashMap::new();
        let all = format!("{all_text}{x86}");
        for c in form.all(&all) {
            calls.insert(name(c.g(1)), words(&all[c.end()..]));
        }
        let mut gives = HashMap::new();
        for c in rx(r#"(?s)call\(name: "(\w+)"[^"]*?gives: \.memory\(length: \d+, end: "\w+"(?:, holds: ([\w.]+))?\)"#).all(&format!("{all_text}{x86}")) {
            gives.insert(name(c.g(1)), c.has(2).then(|| c.g(2).rsplit('.').next().unwrap().to_string()));
        }
        System { gives, calls, at_once: quick(&x86).intersection(&quick(&arm)).copied().collect() }
    }
    /// Why the result does not fit: memory of the system is a loan, and one with addresses has their layout.
    pub fn result(&self, call: &str, t: &T) -> Option<String> {
        let shown = t.to_string();
        let loan = t.n() == "lent" && shown.contains(".shared");
        match self.gives.get(call) {
            None => (t.n() == "lent").then(|| format!("{call} gives no memory")),
            Some(_) if !loan => Some(format!("{call} gives lent[..., host.system, .shared]")),
            Some(Some(l)) if !rx(&format!(r"^lent\[(\[[^\]]*\])?(\w+\.)*{l}\b")).is(&shown) => {
                Some(format!("the system finds addresses there by {l}, not {shown}"))
            }
            _ => None,
        }
    }
    /// The parameters that do not fit the call, and the conditions the call implies.
    pub fn arguments(&self, call: &str, params: &Fields) -> (Vec<String>, Vec<String>) {
        let Some(kinds) = self.calls.get(call) else {
            return (vec![format!("no platform description names {call}")], vec![]);
        };
        if kinds.iter().any(|k| k.starts_with(".takes")) {
            return (vec![format!("{call} takes memory away")], vec![]);
        }
        let given = |k: &str| ![".exactly", ".length_of", ".takes"].iter().any(|p| k.starts_with(p));
        let mine: Vec<(usize, &String)> = kinds.iter().enumerate().filter(|(_, k)| given(k)).collect();
        if mine.len() != params.len() {
            return (vec![format!("{call} has {} arguments, not {}", mine.len(), params.len())], vec![]);
        }
        let names: BTreeMap<usize, Name> = mine.iter().zip(params).map(|((i, _), p)| (*i, p.0)).collect();
        let (mut bad, mut clauses) = (vec![], vec![]);
        for ((_, k), (n, t)) in mine.iter().zip(params) {
            match wrong(k, n, t) {
                Some(w) if k.starts_with(".number") || k.starts_with(".until") || k.starts_with(".keeps") => {
                    bad.push(w)
                }
                Some(w) => {
                    bad.push(w);
                    continue;
                }
                None => {}
            }
            clauses.extend(implied(k, n, &names));
        }
        (bad, clauses)
    }
}

/// The words of a list of arguments up to its `]`; those of a `.words([...])` stand in their order among them.
fn words(t: &str) -> Vec<String> {
    let (mut all, mut one, mut round, mut square) = (vec![], String::new(), 0, 0);
    for c in t.chars() {
        match c {
            ']' if square == 0 => break,
            '[' => square += 1,
            ']' => square -= 1,
            '(' if one == ".words" => one.clear(),
            ')' if round == 0 => {}
            ',' if round == 0 => all.push(std::mem::take(&mut one)),
            c if c.is_whitespace() && one.is_empty() => {}
            c => {
                round += (c == '(') as i32 - (c == ')') as i32;
                one.push(c);
            }
        }
    }
    all.push(one);
    all.retain(|w| w.starts_with('.'));
    all.iter().map(|w| w.split_whitespace().collect::<Vec<_>>().join(" ")).collect()
}

/// Why a parameter does not fit what the call does with it.
fn wrong(k: &str, n: Name, t: &T) -> Option<String> {
    let lent = matches!(t, T::Ref(_, x) if x.n() == "lent");
    let (fits, want) = if k == ".number" {
        (t.is_int(), "is a number".to_string())
    } else if k.starts_with(".until") {
        (t.n() == "deadline", "is a deadline".to_string())
    } else if k.starts_with(".parts") {
        (t.to_string() == "&[]&[]u8", "is a list of texts, &[]&[]u8".to_string())
    } else if k.starts_with(".keeps") {
        (lent, "is a loan".to_string())
    } else {
        (t.is_ref() && (!k.starts_with(".writes") || t.is_mut() || lent), format!("is memory ({k})"))
    };
    (!fits).then(|| format!("{n} {want}, not {t}"))
}

fn implied(k: &str, n: Name, names: &BTreeMap<usize, Name>) -> Vec<String> {
    let mut all = vec![];
    if let Some(x) = rx(r"length: (\d+)(?:, each: (\d+))?").cap(k).filter(|_| !k.starts_with(".l")) {
        let each = if x.has(2) { format!("{} * ", x.g(2)) } else { String::new() };
        all.push(format!("{each}{} <= {n}.len", names[&x.g(1).parse().unwrap()]));
    }
    if let Some(x) = rx(r"most: (\d+)").cap(k) {
        all.push(format!("{} <= {n}.len", x.g(1)));
    }
    all
}
