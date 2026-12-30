// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit and regression tests for `tcb-map` (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (`#[cfg(test)]` unit test suite for `tcb-map`).
//! - **Submodules:**
//!   - [`classification`]: module/path trust classification, TCB tiers, and package discovery.
//!   - [`imports`]: import-DAG layering, spec/package isolation, and whole-process closure.
//!   - [`lines_and_attrs`]: lexer, line rules, forbidden attributes, `Theorems` purity, and spec syntax.
//!   - [`tree_and_rust`]: trust-tree rendering/JSON, `--no-case-studies`, and `tcb_rust_import`.
//!   - [`repo_self_audit`]: live-repo self-audits and Canonical Convention Table synchronization.

use super::*;

mod classification;
mod imports;
mod lines_and_attrs;
mod repo_self_audit;
mod tree_and_rust;

pub(super) fn check(sources: &[(&str, &str)]) -> Vec<Violation> {
    Workspace::from_sources(sources.iter().copied())
        .unwrap()
        .check_all()
}

pub(super) fn has(violations: &[Violation], path: &str, needle: &str) -> bool {
    violations
        .iter()
        .any(|v| v.path == path && v.rule.contains(needle))
}
