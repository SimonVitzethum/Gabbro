//! Memory without contents, `let x: [N]T = uninit` and `x: &out []T`: the part from the front on that is written.
//! The state holds its length as `#w:x`; without such an entry all of `x` is written. The front of an
//! array under fields of a record or tuple is followed too, as `#w:x.field`; a tracked root carries
//! `#u:x`, and a part given `uninit` carries `#u:x.field`. What is not an array index, a range or the
//! whole of such an array is decided by the written-parts rule (`pass/rules/written.rs`); the parts a
//! literal gives, fields and cases among them, are its literal parts there.
use super::*;

pub(super) fn mark(n: &str) -> Str {
    format!("#w:{n}").into()
}

fn use_mark(n: &str) -> Str {
    format!("#u:{n}").into()
}

/// The root and the field steps of a place that are names only, as `x.bytes` or `&mut x`.
pub(super) fn expr_prefix(e: &Ex) -> Option<(Str, Vec<Step>)> {
    match &e.k {
        K::Id(n) => Some((n.clone(), vec![])),
        K::Fld(a, f) => expr_prefix(a).map(|mut p| {
            p.1.push(Step::F(f.clone()));
            p
        }),
        K::Un(o, a) if matches!(&**o, "*" | "&" | "&mut") => expr_prefix(a),
        K::Gen(a, _) | K::Try(a) => expr_prefix(a),
        _ => None,
    }
}

/// The field steps at the front of `c`, and the steps behind them.
fn split(c: &[Step]) -> (&[Step], &[Step]) {
    let n = c.iter().position(|s| !matches!(s, Step::F(_))).unwrap_or(c.len());
    (&c[..n], &c[n..])
}

fn key_of(r: &str, prefix: &[Step]) -> Str {
    let mut s = r.to_string();
    for step in prefix {
        if let Step::F(f) = step {
            s.push('.');
            s.push_str(f);
        }
    }
    s.into()
}

impl Vc {
    /// The variable gets its place with nothing in it.
    pub(super) fn empty(&mut self, n: &str, st: &mut St) {
        st.env.insert(use_mark(n), Val::T(int(1)));
        if let Some(Val::Arr(_)) = st.env.get(n) {
            st.env.insert(mark(n), Val::T(int(0)));
        }
    }
    /// Is the array at this node one whose front is followed? Its own mark says so, or the
    /// root's does; a mark of 0 is a node a whole value was assigned to.
    fn tracked(&self, st: &St, r: &str, prefix: &[Step]) -> bool {
        let key = key_of(r, prefix);
        if let Some(Val::T(w)) = st.env.get(&use_mark(&key)) {
            return *w == int(1);
        }
        st.env.contains_key(&mark(&key))
            || (!prefix.is_empty() && matches!(st.env.get(&use_mark(r)), Some(Val::T(w)) if *w == int(1)))
    }
    /// The length of the written part at a node, if it is followed; a tracked node with no
    /// entry yet has written nothing.
    pub(super) fn front_at(&self, st: &St, r: &str, prefix: &[Step]) -> Option<T> {
        if let Some(Val::T(w)) = st.env.get(&mark(&key_of(r, prefix))) {
            return Some(*w);
        }
        self.tracked(st, r, prefix).then(|| int(0))
    }
    /// The length of the written part, if the name is one whose contents are followed.
    pub(super) fn front(&self, n: &str, st: &St) -> Option<T> {
        self.front_at(st, n, &[])
    }
    /// The node is promised written from the front on: it is followed from nothing on.
    pub(super) fn promise(&mut self, st: &mut St, r: &str, c: &[Step]) {
        let (prefix, _) = split(c);
        let key = key_of(r, prefix);
        st.env.insert(use_mark(&key), Val::T(int(1)));
        st.env.insert(mark(&key), Val::T(int(0)));
    }
    /// Forgets the front of a node and of everything under it.
    fn clear(&self, st: &mut St, r: &str, prefix: &[Step]) {
        let key = key_of(r, prefix);
        if !prefix.is_empty() {
            // This node alone is written whole from now on; its mark says so against the root's.
            st.env.insert(use_mark(&key), Val::T(int(0)));
        }
        let w = mark(&key).to_string();
        let u = use_mark(&key).to_string();
        st.env.retain(|k, _| {
            let k = &**k;
            !(k == w || (prefix.is_empty() && k == u) || k.starts_with(&format!("{w}.")) || k.starts_with(&format!("{u}.")))
        });
        if prefix.is_empty() {
            let w = format!("#w:{r}.");
            let u = format!("#u:{r}.");
            st.env.retain(|k, _| !k.starts_with(&w) && !k.starts_with(&u));
        }
    }
    /// The place `c` of `r` has got a value: the part grows if that place begins in it or right behind it.
    pub(super) fn grows(&mut self, st: &mut St, r: &str, c: &[Step], to: Option<T>) {
        let (prefix, rest) = split(c);
        let key = key_of(r, prefix);
        if rest.is_empty() && to.is_none() {
            // The whole node has a value that is not counted from the front on.
            self.clear(st, r, prefix);
            return;
        }
        let Some(w) = self.front_at(st, r, prefix) else { return };
        let (from, end) = match rest {
            [] => match to {
                Some(n) => (int(0), n),
                None => return,
            },
            [Step::I(i)] => (*i, add(*i, int(1))),
            [Step::S(a, n)] => (*a, add(*a, to.unwrap_or(*n))),
            _ => return,
        };
        st.env.insert(mark(&key), Val::T(ite(and(vec![le(from, w), lt(w, end)]), end, w)));
    }
    /// The place `c` of `r` is given `uninit`: it holds nothing, and no front runs past it.
    pub(super) fn holes(&mut self, st: &mut St, r: &str, c: &[Step]) {
        let (prefix, rest) = split(c);
        let key = key_of(r, prefix);
        let was = self.front_at(st, r, prefix);
        st.env.insert(use_mark(&key), Val::T(int(1)));
        match rest {
            [] => {
                st.env.insert(mark(&key), Val::T(int(0)));
            }
            [Step::I(i)] => {
                // Without an entry the whole array was written; the hole ends the front.
                let w = was.unwrap_or_else(|| match self.getp(st, r, &c[..c.len() - 1]).ok() {
                    Some(Val::Arr(a)) => a.len,
                    _ => *i,
                });
                st.env.insert(mark(&key), Val::T(ite(lt(*i, w), *i, w)));
            }
            [Step::S(a, _)] => {
                let w = was.unwrap_or_else(|| match self.getp(st, r, &c[..c.len() - 1]).ok() {
                    Some(Val::Arr(a)) => a.len,
                    _ => *a,
                });
                st.env.insert(mark(&key), Val::T(ite(lt(*a, w), *a, w)));
            }
            _ => {}
        }
    }
    /// A variable that is lent, handed on or gone through by its name alone.
    pub(super) fn whole(&mut self, e: &Ex, st: &mut St) -> R<()> {
        let mut e = e;
        while let K::Un(o, a) = &e.k {
            if !matches!(&**o, "&" | "&mut" | "*") {
                break;
            }
            e = a;
        }
        match expr_prefix(e) {
            Some((r, c)) => self.is_written(st, &r, &c, e.l, txt(e)),
            _ => Ok(()),
        }
    }
    /// The place is read or lent as a whole: it lies in the written part.
    pub(super) fn is_written(&mut self, st: &mut St, r: &str, c: &[Step], l: i64, text: String) -> R<()> {
        let (prefix, rest) = split(c);
        let Some(w) = self.front_at(st, r, prefix).filter(|_| !st.clause) else { return Ok(()) };
        let end = match rest.first() {
            None => match self.getp(st, r, c).ok() {
                Some(Val::Arr(a)) => a.len,
                _ => return Ok(()),
            },
            Some(Step::I(i)) => add(*i, int(1)),
            Some(Step::S(a, n)) => {
                let some = or(vec![eq(*n, int(0)), le(add(*a, *n), w)]);
                self.ob(st, "unwritten", l, some, text);
                return Ok(());
            }
            _ => return Ok(()),
        };
        self.ob(st, "unwritten", l, le(end, w), text);
        Ok(())
    }
    /// At a return with a result: what `&out` lent is written, or as far as the header says.
    pub(super) fn all_out(&mut self, st: &mut St, t2: &mut St, l: i64) -> R<()> {
        let p = self.p.clone();
        let Some(sg) = p.d(self.d).sig.as_ref() else { return Ok(()) };
        for (n, t) in sg.0.iter().filter(|x| matches!(&*x.1, Tk::R(m, _) if &**m == "out")) {
            let Some(Val::Arr(a)) = st.env.get(n).cloned() else { continue };
            let w = self.front(n, st).unwrap_or(a.len);
            t2.env.insert(mark(n), Val::T(w));
            let said = |x: &Ex| txt(x).contains(&format!("written({n})"));
            if !self.clauses(self.d, "ensures").iter().any(said) {
                self.ob(st, "out", l, eq(w, a.len), format!("{n} is written, all {}", show(t)));
            }
        }
        Ok(())
    }
}
