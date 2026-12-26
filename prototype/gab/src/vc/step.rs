//! The unit of the step limit, section 22.7 of the document. It counts what a decision does, so it is a function of the
//! condition alone, the same on every machine.
use std::cell::Cell;

/// The steps of one effort: what a policy that says nothing (`clause_effort: 1`) gives to one clause.
pub const CLAUSE_STEPS: usize = 10_000_000;
/// The steps for all questions about one function without a policy (`function_effort: 10`).
pub const FUNCTION_STEPS: usize = 100_000_000;

#[derive(Default, Clone, Debug)]
pub struct Steps {
    /// A literal chosen, drawn or taken back, or looked at in a clause.
    pub literals: usize,
    /// A coefficient of a sum written.
    pub coefficients: usize,
    /// A term computed with the values that were found, for a word each of its bits.
    pub terms: usize,
    /// A pair of arguments of functions or of index terms compared.
    pub pairs: usize,
}

impl Steps {
    pub fn total(&self) -> usize {
        self.literals + self.coefficients + self.terms + self.pairs
    }
}

/// A count that goes on where only reading is allowed.
#[derive(Default)]
pub struct Count(Cell<usize>);

impl Count {
    pub fn add(&self, n: usize) {
        self.0.set(self.0.get() + n);
    }
    pub fn take(&self) -> usize {
        self.0.take()
    }
    pub fn get(&self) -> usize {
        self.0.get()
    }
}
