//! The facts of the stage: `d[x, y] = c` means `x <= y + c`; the name 0 is nothing. Every sum is far inside `i128`.
use std::collections::HashMap;

pub type Tm = (u32, i128);
pub const M: i128 = 1 << 64;
const NONE: i128 = i128::MAX;

/// The bounds stand in a square table; every name with a bound has a row and a column.
#[derive(Clone, Default)]
pub struct Facts {
    place: HashMap<u32, usize>,
    free: Vec<usize>,
    width: usize,
    d: Vec<i128>,
    pub bad: bool,
}

impl Facts {
    pub fn get(&self, x: u32, y: u32) -> Option<i128> {
        if x == y {
            return Some(0);
        }
        let v = self.d[self.place.get(&x)? * self.width + self.place.get(&y)?];
        (v != NONE).then_some(v)
    }
    fn place_of(&mut self, x: u32) -> usize {
        if let Some(i) = self.place.get(&x) {
            return *i;
        }
        if self.free.is_empty() {
            self.widen();
        }
        let i = self.free.pop().expect("a free row");
        self.place.insert(x, i);
        i
    }
    fn widen(&mut self) {
        let (old, new) = (self.width, (2 * self.width).max(8));
        let mut d = vec![NONE; new * new];
        for i in 0..old {
            d[i * new..i * new + old].copy_from_slice(&self.d[i * old..(i + 1) * old]);
        }
        self.free.extend((old..new).rev());
        (self.width, self.d) = (new, d);
    }
    /// `x <= y + c`, with all that follows from it.
    pub fn add(&mut self, x: u32, y: u32, c: i128) {
        if self.bad {
            return;
        }
        if x == y {
            self.bad = c < 0;
            return;
        }
        if self.get(x, y).is_some_and(|o| o <= c) {
            return;
        }
        if self.get(y, x).is_some_and(|o| o + c < 0) {
            self.bad = true;
            return;
        }
        let (x, y, w) = (self.place_of(x), self.place_of(y), self.width);
        let below: Vec<(usize, i128)> = (0..w).map(|a| (a, if a == x { 0 } else { self.d[a * w + x] })).collect();
        let above: Vec<(usize, i128)> = (0..w).map(|b| (b, if b == y { 0 } else { self.d[y * w + b] })).collect();
        let above: Vec<(usize, i128)> = above.into_iter().filter(|r| r.1 != NONE).collect();
        for (a, p) in below.into_iter().filter(|l| l.1 != NONE) {
            let row = &mut self.d[a * w..(a + 1) * w];
            for (b, q) in above.iter().filter(|r| r.0 != a) {
                row[*b] = row[*b].min(p + c + q);
            }
        }
    }
    /// `a <= b + k`
    pub fn le(&self, a: Tm, b: Tm, k: i128) -> bool {
        self.bad || self.get(a.0, b.0).map_or(false, |v| v + a.1 - b.1 <= k)
    }
    pub fn addle(&mut self, a: Tm, b: Tm, k: i128) {
        self.add(a.0, b.0, b.1 - a.1 + k)
    }
    pub fn follows(&self, o: &str, a: Tm, b: Tm) -> bool {
        match o {
            "<" => self.le(a, b, -1),
            "<=" => self.le(a, b, 0),
            ">" => self.le(b, a, -1),
            ">=" => self.le(b, a, 0),
            "==" => self.le(a, b, 0) && self.le(b, a, 0),
            _ => self.le(a, b, -1) || self.le(b, a, -1),
        }
    }
    pub fn know(&mut self, o: &str, a: Tm, b: Tm, wrong: bool) {
        match o {
            "<" | "<=" => self.addle(a, b, -((o == "<") as i128)),
            ">" | ">=" => self.addle(b, a, -((o == ">") as i128)),
            "==" => {
                self.addle(a, b, 0);
                self.addle(b, a, 0)
            }
            _ => {
                if if wrong { !self.le(b, a, 0) } else { self.le(a, b, 0) } {
                    self.addle(a, b, -1)
                } else if self.le(b, a, 0) {
                    self.addle(b, a, -1)
                }
            }
        }
    }
    pub fn hi(&self, t: Tm) -> i128 {
        if self.bad {
            0
        } else {
            self.get(t.0, 0).expect("a bound above") + t.1
        }
    }
    pub fn lo(&self, t: Tm) -> i128 {
        if self.bad {
            0
        } else {
            t.1 - self.get(0, t.0).expect("a bound below")
        }
    }
    pub fn forget(&mut self, x: u32) {
        let Some(i) = self.place.remove(&x) else { return };
        let w = self.width;
        self.d[i * w..(i + 1) * w].fill(NONE);
        (0..w).for_each(|a| self.d[a * w + i] = NONE);
        self.free.push(i);
    }
    pub fn new_name(&mut self, x: u32) {
        self.add(0, x, 0);
        self.add(x, 0, M - 1);
    }
    /// What was known of `y` holds for `x`, and nothing else.
    pub fn become_(&mut self, y: u32, x: u32) {
        self.forget(x);
        if let Some(i) = self.place.remove(&y) {
            self.place.insert(x, i);
        }
    }
    /// What both know, for the place where two ways meet.
    pub fn meet(&self, o: &Facts) -> Facts {
        if self.bad {
            return o.clone();
        }
        if o.bad {
            return self.clone();
        }
        let mut both = self.clone();
        for (x, i) in &self.place {
            for (y, j) in &self.place {
                let v = &mut both.d[i * self.width + j];
                if *v != NONE && i != j {
                    *v = o.get(*x, *y).map_or(NONE, |w| w.max(*v));
                }
            }
        }
        both
    }
}
