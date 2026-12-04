// Copyright 2026 Google LLC; SPDX-License-Identifier: Apache-2.0.
// See `third_party/libsignal/README.md` and `BugInjection/README.md`.
//
// Generic witness replayer of the bug-injection framework. It reads a witness-input file (the
// environment's calls and their free arguments, as byte expressions), drives the `libsignal-cli`
// CLI binary (`CompRefinesCliElf`) on provisioned party directories in that order, and RECORDS the
// structured CLI events (`CliEvent.run` carrying `RunEvent { party, cmd, input, coins, exit }`;
// `clear` emits no event per D7). It prints one JSON object: the setup bytes, the Kyber
// ciphertexts Bob received, the events (`evs`), per-call results, and any calls the statement's
// environment (`CliNextCall`) does not allow. Nothing here is specific to a bug.
//
// This file is ORIGINAL code written for this repository; it copies no upstream source.
//
// Usage: `libsignal-bug-harness <witness-inputs.json> [<statement>]`.

use std::cell::{Cell, RefCell};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use libsignal_protocol::{
    GenericSignedPreKey, IdentityKeyPair, KeyPair, KyberPreKeyId, KyberPreKeyRecord, PreKeyId,
    PreKeyRecord, PreKeySignalMessage, SessionRecord, SignalMessage, SignedPreKeyId,
    SignedPreKeyRecord, Timestamp, kem,
};
use serde_json::{Value, json};

// ---------------------------------------------------------------------------
// Deterministic coin stream and recorded `CliEvent` log
// ---------------------------------------------------------------------------

thread_local! {
    static HOOK_STATE: Cell<u64> = const { Cell::new(0) };
    static EVENTS: RefCell<Vec<Value>> = const { RefCell::new(Vec::new()) };
}

fn splitmix(s: &Cell<u64>) -> u64 {
    let mut z = s.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
    s.set(z);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn record_run(
    who: u32,
    cmd: Value,
    input: &[u8],
    coins: &[u8],
    code: Option<i32>,
    stdout: &[u8],
) {
    let party = if who == 0 { "alice" } else { "bob" };
    let exit = code.map(|c| json!({"code": c as u32, "stdout": hex(stdout)}));
    EVENTS.with(|e| {
        e.borrow_mut().push(json!({
            "kind": "run",
            "party": party,
            "cmd": cmd,
            "input": hex(input),
            "coins": hex(coins),
            "exit": exit,
        }));
    });
}

fn record_leak(who: u32, secret: &[u8]) {
    let party = if who == 0 { "alice" } else { "bob" };
    EVENTS.with(|e| {
        e.borrow_mut().push(json!({
            "kind": "leak",
            "party": party,
            "secret": hex(secret),
        }));
    });
}

fn record_clear(who: u32) {
    let party = if who == 0 { "alice" } else { "bob" };
    EVENTS.with(|e| {
        e.borrow_mut().push(json!({
            "kind": "clear",
            "party": party,
        }));
    });
}

struct TestRng(Cell<u64>);

impl rand_core::RngCore for TestRng {
    fn next_u32(&mut self) -> u32 {
        splitmix(&self.0) as u32
    }
    fn next_u64(&mut self) -> u64 {
        splitmix(&self.0)
    }
    fn fill_bytes(&mut self, dst: &mut [u8]) {
        for chunk in dst.chunks_mut(8) {
            let w = splitmix(&self.0).to_le_bytes();
            chunk.copy_from_slice(&w[..chunk.len()]);
        }
    }
}
impl rand_core::CryptoRng for TestRng {}

struct RecordingRng<R> {
    inner: R,
    u32s: Vec<u32>,
    bytes: Vec<u8>,
}

impl<R> RecordingRng<R> {
    fn new(inner: R) -> Self {
        Self { inner, u32s: Vec::new(), bytes: Vec::new() }
    }
    fn clear(&mut self) {
        self.u32s.clear();
        self.bytes.clear();
    }
}

impl<R: rand_core::RngCore> rand_core::RngCore for RecordingRng<R> {
    fn next_u32(&mut self) -> u32 {
        let v = self.inner.next_u32();
        self.u32s.push(v);
        v
    }
    fn next_u64(&mut self) -> u64 {
        self.inner.next_u64()
    }
    fn fill_bytes(&mut self, dst: &mut [u8]) {
        self.inner.fill_bytes(dst);
        self.bytes.extend_from_slice(dst);
    }
}
impl<R: rand_core::CryptoRng> rand_core::CryptoRng for RecordingRng<R> {}

// ---------------------------------------------------------------------------
// The setup (the statement's `Records`): generated from a seed, optional one-time prekey
// ---------------------------------------------------------------------------

struct Setup {
    alice: IdentityKeyPair,
    bob: IdentityKeyPair,
    spk: KeyPair,
    kpk: kem::KeyPair,
    spk_sig: Vec<u8>,
    kpk_sig: Vec<u8>,
    opk: Option<(u32, KeyPair)>,
    reg_a: u32,
    reg_b: u32,
    spk_id: u32,
    kpk_id: u32,
}

struct KeygenCoins {
    n_a: u32,
    n_b: u32,
    coins_a: Vec<u8>,
    coins_b: Vec<u8>,
}

fn make_setup(seed: u64, with_opk: bool) -> (Setup, KeygenCoins) {
    use rand_core::RngCore;
    let mut rng = RecordingRng::new(TestRng(Cell::new(seed)));
    rng.clear();
    let alice = IdentityKeyPair::generate(&mut rng);
    rng.clear();
    let bob = IdentityKeyPair::generate(&mut rng);
    rng.clear();
    let spk = KeyPair::generate(&mut rng);
    rng.clear();
    let kpk = kem::KeyPair::generate(kem::KeyType::Kyber1024, &mut rng);
    assert_eq!(rng.u32s.len(), 64, "Kyber1024::generate must draw 64 next_u32 values");
    assert!(rng.bytes.is_empty(), "Kyber1024::generate unexpectedly called fill_bytes");
    let lr_kyber_seed: [u8; 64] = std::array::from_fn(|j| rng.u32s[j] as u8);
    rng.clear();
    let spk_sig =
        bob.private_key().calculate_signature(&spk.public_key.serialize(), &mut rng).unwrap().to_vec();
    assert_eq!(rng.bytes.len(), 64, "calculate_signature(spk) must draw 64 bytes");
    assert!(rng.u32s.is_empty(), "calculate_signature(spk) unexpectedly called next_u32");
    let spk_nonce = rng.bytes.clone();
    rng.clear();
    let kpk_sig =
        bob.private_key().calculate_signature(&kpk.public_key.serialize(), &mut rng).unwrap().to_vec();
    assert_eq!(rng.bytes.len(), 64, "calculate_signature(kpk) must draw 64 bytes");
    assert!(rng.u32s.is_empty(), "calculate_signature(kpk) unexpectedly called next_u32");
    let kpk_nonce = rng.bytes.clone();
    let opk = if with_opk {
        rng.clear();
        Some((3, KeyPair::generate(&mut rng)))
    } else {
        None
    };

    let reg_a: u32 = 1111;
    let reg_b: u32 = 2222;
    let n_a: u32 = 0;
    let n_b: u32 = u32::from(with_opk);

    let mut coins_a = Vec::with_capacity(452);
    coins_a.extend_from_slice(&alice.private_key().serialize());
    coins_a.extend_from_slice(&reg_a.to_le_bytes());
    let mut extra_a = [0u8; 416];
    TestRng(Cell::new(seed ^ 0xA11C_E000)).fill_bytes(&mut extra_a);
    coins_a.extend_from_slice(&extra_a);
    assert_eq!(coins_a.len(), 452);

    let mut coins_b = Vec::with_capacity(452 + 352 * n_b as usize);
    coins_b.extend_from_slice(&bob.private_key().serialize());
    coins_b.extend_from_slice(&reg_b.to_le_bytes());
    coins_b.extend_from_slice(&spk.private_key.serialize());
    coins_b.extend_from_slice(&spk_nonce);
    let mut lr_stride4 = [0u8; 256];
    for (j, &b) in lr_kyber_seed.iter().enumerate() {
        lr_stride4[4 * j] = b;
    }
    coins_b.extend_from_slice(&lr_stride4);
    coins_b.extend_from_slice(&kpk_nonce);
    if let Some((_, ref opk_kp)) = opk {
        coins_b.extend_from_slice(&opk_kp.private_key.serialize());
        let mut extra_b = [0u8; 320];
        TestRng(Cell::new(seed ^ 0xB0B1_0000)).fill_bytes(&mut extra_b);
        coins_b.extend_from_slice(&extra_b);
    }
    assert_eq!(coins_b.len(), 452 + 352 * n_b as usize);

    let setup = Setup {
        alice,
        bob,
        spk,
        kpk,
        spk_sig,
        kpk_sig,
        opk,
        reg_a,
        reg_b,
        spk_id: 7,
        kpk_id: 9,
    };
    let kg = KeygenCoins { n_a, n_b, coins_a, coins_b };
    (setup, kg)
}

impl Setup {
    /// Bob's honest bundle (1813 bytes, `parse_bundle`; `HonestBundle`) with explicit pre-key IDs.
    fn honest_bundle_with_ids(&self, spk_id: u32, kpk_id: u32, opk_id: u32) -> Vec<u8> {
        let mut v = self.reg_b.to_le_bytes().to_vec();
        if let Some((_, ref opk)) = self.opk {
            v.push(1u8);
            v.extend_from_slice(&opk_id.to_le_bytes());
            v.extend_from_slice(&opk.public_key.serialize());
        } else {
            v.extend_from_slice(&[0u8; 38]);
        }
        v.extend_from_slice(&spk_id.to_le_bytes());
        v.extend_from_slice(&self.spk.public_key.serialize());
        v.extend_from_slice(&self.spk_sig);
        v.extend_from_slice(&kpk_id.to_le_bytes());
        v.extend_from_slice(&self.kpk.public_key.serialize());
        v.extend_from_slice(&self.kpk_sig);
        v.extend_from_slice(&self.bob.identity_key().serialize());
        v
    }

    /// Bob's honest bundle (1813 bytes, `parse_bundle`; `HonestBundle`).
    fn honest_bundle(&self) -> Vec<u8> {
        let opk_id = self.opk.as_ref().map(|(id, _)| *id).unwrap_or(0);
        self.honest_bundle_with_ids(self.spk_id, self.kpk_id, opk_id)
    }
}

// ---------------------------------------------------------------------------
// Byte expressions of the witness inputs
// ---------------------------------------------------------------------------

/// One completed call: what stdout message it returned (`None` = null).
struct CallResult {
    message: Option<Vec<u8>>,
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn find(hay: &[u8], needle: &[u8]) -> usize {
    hay.windows(needle.len()).position(|w| w == needle).expect("needle not found")
}

/// Evaluate a byte expression:
///   {"hex": "…"} | {"utf8": "…"} | {"honest_bundle": true}
///   {"message_of": i}             the message call `i` returned
///   {"slice": e, "after": e', "offset": k, "len": n}

///       `n` bytes of `e`, `k` bytes after the first occurrence of `e'`
///   {"replace": e, "find": e', "with": e''}   first occurrence of `e'` in `e` replaced
///   {"or_at": e, "after": e', "offset": k, "mask": "80"}   byte `k` after `e'` OR-ed with `mask`
fn eval(x: &Value, s: &Setup, done: &[CallResult], keygen_mode: bool) -> Vec<u8> {
    let sub = |k: &str| eval(&x[k], s, done, keygen_mode);
    if let Some(h) = x.get("hex") {
        unhex(h.as_str().unwrap())
    } else if let Some(t) = x.get("utf8") {
        t.as_str().unwrap().as_bytes().to_vec()
    } else if x.get("honest_bundle").is_some() {
        if keygen_mode {
            s.honest_bundle_with_ids(1, 1, 1)
        } else {
            s.honest_bundle()
        }
    } else if let Some(i) = x.get("message_of") {
        done[i.as_u64().unwrap() as usize].message.clone().expect("that call returned null")
    } else if x.get("slice").is_some() {
        let b = sub("slice");
        let at = find(&b, &sub("after")) + x["offset"].as_u64().unwrap() as usize;
        b[at..at + x["len"].as_u64().unwrap() as usize].to_vec()
    } else if x.get("replace").is_some() {
        let mut b = sub("replace");
        let (needle, with) = (sub("find"), sub("with"));
        let at = find(&b, &needle);
        b.splice(at..at + needle.len(), with);
        b
    } else if x.get("or_at").is_some() {
        let mut b = sub("or_at");
        let at = find(&b, &sub("after")) + x["offset"].as_u64().unwrap() as usize;
        b[at] |= unhex(x["mask"].as_str().unwrap())[0];
        b
    } else {
        panic!("unknown byte expression {x}")
    }
}

// ---------------------------------------------------------------------------
// Calls and statement-environment (`AttackerTurn` / `NextCall`) checks
// ---------------------------------------------------------------------------

const STMT_COMP_CLI: &str = "DY.Libsignal.Composed.Refinement.Cli.CompRefinesCliElf";
const STMT_COMP_CLI_KEYGEN: &str = "DY.Libsignal.Composed.Refinement.Keygen.CompRefinesCliKeygen";

const ALICE_UUID: &str = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b";
const BOB_UUID: &str = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6";
const ALICE_ADDR: &str = "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1";
const BOB_ADDR: &str = "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1";
const PARTY_DIRS: [&str; 11] = [
    "identities",
    "sessions",
    "signed-pre-keys",
    "one-time-pre-keys",
    "one-time-kyber-pre-keys",
    "last-resort-kyber-pre-keys",
    "public",
    "public/signed-pre-keys",
    "public/one-time-pre-keys",
    "public/one-time-kyber-pre-keys",
    "public/last-resort-kyber-pre-keys",
];

/// Parse a wire `PreKeySignalMessage` (`0x03 ‖ body`).
fn parse_prekey_wire(b: &[u8]) -> Option<PreKeySignalMessage> {
    let [3, body @ ..] = b else { return None };
    PreKeySignalMessage::try_from(body).ok()
}

/// `PqFromHonest` (`DEV-TR-SPQR-MSG`, `Refinement/Composed/Statement.lean`): if
/// `body` decodes as a `SignalMessage`, its `pq_ratchet` equals that of one of `sent`.
/// Checks Lean's unpatched `SignalMessage.tryFrom` version guard (`3 <= (b[0] >> 4) <= 4` and
/// `b.len() >= 9`) upfront so mutants that alter `SignalMessage::try_from`'s nibble check
/// (such as `nsb-syn-39`) still evaluate `ValidCall` against the unpatched specification.
fn pq_from_honest(sent: &[Vec<u8>], body: &[u8]) -> bool {
    if body.len() < 9 || !(3..=4).contains(&(body[0] >> 4)) {
        return true;
    }
    let Ok(m) = SignalMessage::try_from(body) else { return true };
    sent.iter().any(|s| {
        s.len() >= 9
            && (3..=4).contains(&(s[0] >> 4))
            && SignalMessage::try_from(s.as_slice())
                .map(|m2| m2.pq_ratchet() == m.pq_ratchet())
                .unwrap_or(false)
    })
}

/// `sentBody` (`Refinement/Composed/Statement.lean`): the `SignalMessage` body of a
/// sent wire message (`0x02 ‖ body` or the inner message of `0x03 ‖ PreKeySignalMessage`).
fn sent_body(msg: &[u8]) -> Option<Vec<u8>> {
    match msg.first() {
        Some(&2) => Some(msg[1..].to_vec()),
        Some(&3) => parse_prekey_wire(msg).map(|pk| pk.message().serialized().to_vec()),
        _ => None,
    }
}

/// Read a protobuf varint at the start of `s`, returning `(value, rest)`.
fn read_varint(mut s: &[u8]) -> Option<(usize, &[u8])> {
    let mut val = 0usize;
    let mut shift = 0;
    while let Some((&b, rest)) = s.split_first() {
        s = rest;
        val |= ((b & 0x7f) as usize) << shift;
        if b & 0x80 == 0 {
            return Some((val, s));
        }
        shift += 7;
        if shift >= 64 {
            return None;
        }
    }
    None
}

/// Collect length-delimited (wire type 2) fields `(field_number, bytes)` of a protobuf message.
fn pb_len_fields(mut s: &[u8]) -> Option<Vec<(usize, &[u8])>> {
    let mut out = Vec::new();
    while !s.is_empty() {
        let (key, rest) = read_varint(s)?;
        let (tag, wt) = (key >> 3, key & 7);
        match wt {
            0 => {
                let (_, rest) = read_varint(rest)?;
                s = rest;
            }
            1 => {
                if rest.len() < 8 {
                    return None;
                }
                s = &rest[8..];
            }
            2 => {
                let (len, rest) = read_varint(rest)?;
                if rest.len() < len {
                    return None;
                }
                out.push((tag, &rest[..len]));
                s = &rest[len..];
            }
            5 => {
                if rest.len() < 4 {
                    return None;
                }
                s = &rest[4..];
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Read the proto3 `uint32` varint field `target_tag` (wire type 0) of a protobuf message,
/// returning `Some(0)` when omitted (proto3 default) and using last-write-wins when repeated.
fn pb_u32_field(mut s: &[u8], target_tag: usize) -> Option<u32> {
    let mut val = 0u32;
    while !s.is_empty() {
        let (key, rest) = read_varint(s)?;
        let (tag, wt) = (key >> 3, key & 7);
        match wt {
            0 => {
                let (v, rest) = read_varint(rest)?;
                if tag == target_tag {
                    val = u32::try_from(v).ok()?;
                }
                s = rest;
            }
            1 => {
                if rest.len() < 8 {
                    return None;
                }
                s = &rest[8..];
            }
            2 => {
                let (len, rest) = read_varint(rest)?;
                if rest.len() < len {
                    return None;
                }
                s = &rest[len..];
            }
            5 => {
                if rest.len() < 4 {
                    return None;
                }
                s = &rest[4..];
            }
            _ => return None,
        }
    }
    Some(val)
}

/// Last non-empty length-delimited field `target_tag` in protobuf message `s`.
fn pb_last_nonempty_bytes(s: &[u8], target_tag: usize) -> Option<&[u8]> {
    let fields = pb_len_fields(s)?;
    let (_, bytes) = fields.into_iter().rfind(|&(t, _)| t == target_tag)?;
    if bytes.is_empty() {
        None
    } else {
        Some(bytes)
    }
}

/// Read `RecordStructure.current_session` (field 1) from a serialized `SessionRecord`.
fn read_current_session(rec: &[u8]) -> Option<&[u8]> {
    pb_last_nonempty_bytes(rec, 1)
}

/// Read `current.root_key` (`SessionStructure` field 4, `KeyInRecord` disjunct 1).
fn read_root_key(rec: &[u8]) -> Option<Vec<u8>> {
    pb_last_nonempty_bytes(read_current_session(rec)?, 4).map(<[u8]>::to_vec)
}

/// Read `current.pq_ratchet_state` (`SessionStructure` field 15, `KeyInRecord` disjunct 4).
fn read_spqr_state(rec: &[u8]) -> Option<Vec<u8>> {
    pb_last_nonempty_bytes(read_current_session(rec)?, 15).map(<[u8]>::to_vec)
}

/// Read `chain.chain_key.key` (`Chain` field 3 -> `ChainKey` field 2).
fn read_chain_key_from_chain(chain: &[u8]) -> Option<Vec<u8>> {
    let ck_msg = pb_last_nonempty_bytes(chain, 3)?;
    pb_last_nonempty_bytes(ck_msg, 2).map(<[u8]>::to_vec)
}

/// Read `current.sender_chain.sender_ratchet_key_private` (`SessionStructure` field 6 -> field 2,
/// `KeyInRecord` disjunct 2a).
fn read_sender_chain_priv(rec: &[u8]) -> Option<Vec<u8>> {
    let sc = pb_last_nonempty_bytes(read_current_session(rec)?, 6)?;
    pb_last_nonempty_bytes(sc, 2).map(<[u8]>::to_vec)
}

/// Read `current.sender_chain.chain_key.key` (`SessionStructure` field 6 -> field 3 -> field 2,
/// `KeyInRecord` disjunct 2b).
fn read_sender_chain_key(rec: &[u8]) -> Option<Vec<u8>> {
    let sc = pb_last_nonempty_bytes(read_current_session(rec)?, 6)?;
    read_chain_key_from_chain(sc)
}

/// Read `current.receiver_chains[idx].sender_ratchet_key_private` from a serialized `SessionRecord`
/// (`KeyInRecord` disjunct 3a, `Symbolic/Specifications/Concrete/SessionRecord.lean`), if non-empty.
fn read_recv_chain_priv(rec: &[u8], idx: usize) -> Option<Vec<u8>> {
    let cur = read_current_session(rec)?;
    let (_, chain) = pb_len_fields(cur)?.into_iter().filter(|&(t, _)| t == 7).nth(idx)?;
    pb_last_nonempty_bytes(chain, 2).map(<[u8]>::to_vec)
}

/// Read `current.receiver_chains[idx].chain_key.key` (`SessionStructure` field 7[idx] -> field 3 ->
/// field 2, `KeyInRecord` disjunct 3b), if non-empty.
fn read_recv_chain_key(rec: &[u8], idx: usize) -> Option<Vec<u8>> {
    let cur = read_current_session(rec)?;
    let (_, chain) = pb_len_fields(cur)?.into_iter().filter(|&(t, _)| t == 7).nth(idx)?;
    read_chain_key_from_chain(chain)
}

#[derive(Clone, Copy, Debug)]
enum SkippedKeyLookup {
    Pos(usize),
    Counter(u32),
}

/// Read a cached skipped message-key `seed` (`Chain.MessageKey` field 5) from
/// `current.receiver_chains[chain_idx].message_keys` (`SessionStructure` field 7[chain_idx] ->
/// repeated field 4, `KeyInRecord` disjunct 3c), selected either by 0-based `Pos` in `message_keys`
/// or by `MessageKey.index` (`Counter`, field 1, defaulting to `0` when omitted in proto3).
fn read_skipped_message_key_seed(
    rec: &[u8],
    chain_idx: usize,
    lookup: SkippedKeyLookup,
) -> Option<Vec<u8>> {
    let cur = read_current_session(rec)?;
    let (_, chain) = pb_len_fields(cur)?.into_iter().filter(|&(t, _)| t == 7).nth(chain_idx)?;
    let mks: Vec<&[u8]> = pb_len_fields(chain)?
        .into_iter()
        .filter_map(|(t, b)| (t == 4).then_some(b))
        .collect();
    match lookup {
        SkippedKeyLookup::Pos(pos) => {
            let mk = *mks.get(pos)?;
            pb_last_nonempty_bytes(mk, 5).map(<[u8]>::to_vec)
        }
        SkippedKeyLookup::Counter(counter) => {
            for mk in mks {
                if pb_u32_field(mk, 1)? == counter {
                    return pb_last_nonempty_bytes(mk, 5).map(<[u8]>::to_vec);
                }
            }
            None
        }
    }
}

/// Dispatch a non-`"opk"` `"secret"` selector against a serialized `SessionRecord` (`KeyInRecord`).
fn select_session_leak_secret(rec: Option<&[u8]>, secret_spec: &Value) -> Option<Vec<u8>> {
    if let Some(s) = secret_spec.as_str() {
        return match s {
            "spqr" => rec.and_then(read_spqr_state),
            "chain_key" | "sender_chain_key" => rec.and_then(read_sender_chain_key),
            "message_keys" => {
                rec.and_then(|r| read_skipped_message_key_seed(r, 0, SkippedKeyLookup::Pos(0)))
            }
            "root_key" => rec.and_then(read_root_key),
            "sender_chain_priv" => rec.and_then(read_sender_chain_priv),
            _ => panic!("unknown leak secret {secret_spec}"),
        };
    }
    if secret_spec.get("spqr").and_then(Value::as_bool) == Some(true) {
        return rec.and_then(read_spqr_state);
    }
    if secret_spec.get("root_key").and_then(Value::as_bool) == Some(true) {
        return rec.and_then(read_root_key);
    }
    if secret_spec.get("sender_chain_priv").and_then(Value::as_bool) == Some(true) {
        return rec.and_then(read_sender_chain_priv);
    }
    if secret_spec.get("sender_chain_key").and_then(Value::as_bool) == Some(true) {
        return rec.and_then(read_sender_chain_key);
    }
    if let Some(idx) = secret_spec.get("recv_chain_priv").and_then(Value::as_u64) {
        return rec.and_then(|r| read_recv_chain_priv(r, idx as usize));
    }
    if let Some(idx) = secret_spec.get("recv_chain_key").and_then(Value::as_u64) {
        return rec.and_then(|r| read_recv_chain_key(r, idx as usize));
    }
    if let Some(ck_spec) = secret_spec.get("chain_key") {
        if ck_spec.as_str() == Some("sender") {
            return rec.and_then(read_sender_chain_key);
        }
        if let Some(idx) = ck_spec.as_u64() {
            return rec.and_then(|r| read_recv_chain_key(r, idx as usize));
        }
        if let Some(idx) = ck_spec.get("recv").and_then(Value::as_u64) {
            return rec.and_then(|r| read_recv_chain_key(r, idx as usize));
        }
        panic!("invalid chain_key leak selector {secret_spec}");
    }
    if let Some(mk_spec) = secret_spec.get("message_keys") {
        if let Some(pos) = mk_spec.as_u64() {
            return rec.and_then(|r| {
                read_skipped_message_key_seed(r, 0, SkippedKeyLookup::Pos(pos as usize))
            });
        }
        if let Some(obj) = mk_spec.as_object() {
            let chain_idx = obj.get("chain").and_then(Value::as_u64).unwrap_or(0) as usize;
            let lookup = if let Some(counter) = obj
                .get("counter")
                .or_else(|| obj.get("index"))
                .and_then(Value::as_u64)
            {
                SkippedKeyLookup::Counter(
                    u32::try_from(counter).expect("message_keys counter fits in u32"),
                )
            } else if let Some(pos) = obj.get("pos").and_then(Value::as_u64) {
                SkippedKeyLookup::Pos(pos as usize)
            } else {
                panic!(
                    "message_keys leak object must specify `counter` (or `index`) or `pos`: {secret_spec}"
                );
            };
            return rec.and_then(|r| read_skipped_message_key_seed(r, chain_idx, lookup));
        }
        panic!("invalid message_keys leak selector {secret_spec}");
    }
    panic!("unknown leak secret {secret_spec}");
}

/// Read Bob's unconsumed one-time pre-key secret from `one-time-pre-keys/<opk_id>` (`KeyInDir`), if
/// the file is still non-empty on disk.
fn read_opk_priv(bob_dir: &Path, opk_id: u32) -> Option<Vec<u8>> {
    let bytes = non_empty_file(&bob_dir.join(format!("one-time-pre-keys/{opk_id}")))?;
    let rec = PreKeyRecord::deserialize(&bytes).ok()?;
    let priv_bytes = rec.private_key().ok()?.serialize().to_vec();
    if priv_bytes.is_empty() {
        None
    } else {
        Some(priv_bytes)
    }
}

/// `SingleSession rec` (`DEV-C-PREV`, `Refinement/Composed/Statement.lean:530`):
/// serialized `SessionRecord` `rec` has only field 1 (`current_session`, tag `0x0a`) and no field 2
/// (`previous_sessions`, tag `0x12`), i.e., `rr.previous = []`.
fn single_session(rec: &[u8]) -> bool {
    let Some((0x0a, after_tag)) = read_varint(rec) else { return false };
    let Some((len, after_len)) = read_varint(after_tag) else { return false };
    after_len.len() == len && SessionRecord::deserialize(rec).is_ok()
}

/// `PromoteMatch rec b` (`DEV-C-PREV`, `Refinement/Composed/Statement.lean:524`):
/// `rec` has no previous session (`single_session`) and its current session's `alice_base_key`
/// equals `b`'s base key.
fn promote_match(rec: &[u8], b: &[u8]) -> bool {
    let Some(pk) = parse_prekey_wire(b) else { return false };
    single_session(rec)
        && SessionRecord::deserialize(rec)
            .ok()
            .and_then(|r| {
                r.alice_base_key().ok().map(|k| k == pk.base_key().serialize().as_ref())
            })
            .unwrap_or(false)
}

fn draw_coins(len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    HOOK_STATE.with(|s| {
        for chunk in out.chunks_mut(8) {
            let w = splitmix(s).to_le_bytes();
            chunk.copy_from_slice(&w[..chunk.len()]);
        }
    });
    out
}

/// `parseBundleFiles` + `bundleBlob` (`Symbolic/Specifications/Refinement/Statement.lean:140-198`):
/// reconstructs the 1813-byte bundle blob as `runInput` records it from `bundle/`, or `[]` if
/// `read_bundle` fails.
fn read_bundle_blob(bundle_dir: &Path) -> Vec<u8> {
    let read = |name: &str| std::fs::read(bundle_dir.join(name)).unwrap_or_default();
    let parse_ec = |bs: &[u8]| -> Option<Vec<u8>> {
        if bs.first() == Some(&0x05) && bs.len() >= 33 {
            Some(bs[..33].to_vec())
        } else {
            None
        }
    };
    let parse_kyber = |bs: &[u8]| -> Option<Vec<u8>> {
        if bs.first() == Some(&0x08) && bs.len() == 1569 {
            Some(bs.to_vec())
        } else {
            None
        }
    };
    fn split_signed(bs: &[u8]) -> Option<(&[u8], &[u8], &[u8])> {
        if bs.len() < 4 + 64 {
            return None;
        }
        let rest = &bs[4..];
        let cut = rest.len() - 64;
        Some((&bs[..4], &rest[..cut], &rest[cut..]))
    }

    let id_file = read("identity-key");
    let reg_file = read("registration-id");
    let spk_file = read("signed-pre-key");
    let kpk_file = read("kyber-pre-key");
    let opk_file = read("one-time-pre-key");

    let Some(id_key) = parse_ec(&id_file) else { return Vec::new() };
    if reg_file.len() != 4 {
        return Vec::new();
    }
    let Some((spk_id, spk_raw, spk_sig)) = split_signed(&spk_file) else { return Vec::new() };
    let Some((kpk_id, kpk_raw, kpk_sig)) = split_signed(&kpk_file) else { return Vec::new() };
    let opk_blob = if opk_file.is_empty() {
        vec![0u8; 38]
    } else if opk_file.len() >= 4 {
        let Some(opk_key) = parse_ec(&opk_file[4..]) else { return Vec::new() };
        let mut v = vec![1u8];
        v.extend_from_slice(&opk_file[..4]);
        v.extend_from_slice(&opk_key);
        v
    } else {
        return Vec::new();
    };
    let Some(spk_key) = parse_ec(spk_raw) else { return Vec::new() };
    let Some(kpk_key) = parse_kyber(kpk_raw) else { return Vec::new() };

    let mut out = Vec::with_capacity(1813);
    out.extend_from_slice(&reg_file);
    out.extend_from_slice(&opk_blob);
    out.extend_from_slice(spk_id);
    out.extend_from_slice(&spk_key);
    out.extend_from_slice(spk_sig);
    out.extend_from_slice(kpk_id);
    out.extend_from_slice(&kpk_key);
    out.extend_from_slice(kpk_sig);
    out.extend_from_slice(&id_key);
    out
}

fn non_empty_file(path: &Path) -> Option<Vec<u8>> {
    std::fs::read(path).ok().filter(|v| !v.is_empty())
}

fn dir_files_bounded(dir: &Path) -> bool {
    let Ok(rd) = std::fs::read_dir(dir) else { return true };
    for ent in rd {
        let Ok(ent) = ent else { return false };
        let Ok(ft) = ent.file_type() else { return false };
        if ft.is_dir() {
            if !dir_files_bounded(&ent.path()) {
                return false;
            }
        } else if ft.is_file() {
            let Ok(meta) = ent.metadata() else { return false };
            if meta.len() >= (1u64 << 31) {
                return false;
            }
        }
    }
    true
}

fn provision_cli_dirs(workdir: &Path, s: &Setup) -> (PathBuf, PathBuf) {
    let alice_dir = workdir.join("alice");
    let bob_dir = workdir.join("bob");
    for party in [&alice_dir, &bob_dir] {
        for sub in PARTY_DIRS {
            std::fs::create_dir_all(party.join(sub)).unwrap();
        }
    }
    std::fs::write(alice_dir.join("address"), ALICE_ADDR.as_bytes()).unwrap();
    std::fs::write(alice_dir.join("identity-key-pair"), &*s.alice.serialize()).unwrap();
    std::fs::write(alice_dir.join("registration-id"), s.reg_a.to_le_bytes()).unwrap();
    std::fs::write(
        alice_dir.join("identities").join(BOB_UUID),
        &*s.bob.identity_key().serialize(),
    )
    .unwrap();

    std::fs::write(bob_dir.join("address"), BOB_ADDR.as_bytes()).unwrap();
    std::fs::write(bob_dir.join("identity-key-pair"), &*s.bob.serialize()).unwrap();
    std::fs::write(bob_dir.join("registration-id"), s.reg_b.to_le_bytes()).unwrap();
    std::fs::write(
        bob_dir.join("identities").join(ALICE_UUID),
        &*s.alice.identity_key().serialize(),
    )
    .unwrap();
    let spk_rec = SignedPreKeyRecord::new(
        SignedPreKeyId::from(s.spk_id),
        Timestamp::from_epoch_millis(0),
        &s.spk,
        &s.spk_sig,
    )
    .serialize()
    .unwrap();
    std::fs::write(bob_dir.join(format!("signed-pre-keys/{}", s.spk_id)), &spk_rec).unwrap();
    let kpk_rec = KyberPreKeyRecord::new(
        KyberPreKeyId::from(s.kpk_id),
        Timestamp::from_epoch_millis(0),
        &s.kpk,
        &s.kpk_sig,
    )
    .serialize()
    .unwrap();
    std::fs::write(bob_dir.join(format!("last-resort-kyber-pre-keys/{}", s.kpk_id)), &kpk_rec)
        .unwrap();
    std::fs::write(bob_dir.join(format!("last-resort-kyber-pre-keys/{}.base-keys", s.kpk_id)), [])
        .unwrap();
    if let Some((opk_id, ref opk)) = s.opk {
        let opk_rec = PreKeyRecord::new(PreKeyId::from(opk_id), opk).serialize().unwrap();
        std::fs::write(bob_dir.join(format!("one-time-pre-keys/{opk_id}")), &opk_rec).unwrap();
    }
    (alice_dir, bob_dir)
}

fn boot_cli_dirs_via_keygen(
    cli_bin: &str,
    workdir: &Path,
    s: &Setup,
    kg: &KeygenCoins,
) -> (PathBuf, PathBuf) {
    let alice_dir = workdir.join("alice");
    let bob_dir = workdir.join("bob");
    for party in [&alice_dir, &bob_dir] {
        for sub in PARTY_DIRS {
            std::fs::create_dir_all(party.join(sub)).unwrap();
        }
    }

    let n_a_str = kg.n_a.to_string();
    std::fs::write(alice_dir.join("coins"), &kg.coins_a).unwrap();
    let (code_a, stdout_a) =
        run_cli_cmd(cli_bin, &alice_dir, &["keygen", ALICE_ADDR, &n_a_str], &[]);
    let _ = std::fs::remove_file(alice_dir.join("coins"));
    assert_eq!(code_a, Some(0), "keygen alice failed with exit code {code_a:?}");
    assert!(
        stdout_a.is_empty(),
        "keygen alice wrote non-empty stdout ({} bytes)",
        stdout_a.len()
    );

    let n_b_str = kg.n_b.to_string();
    std::fs::write(bob_dir.join("coins"), &kg.coins_b).unwrap();
    let (code_b, stdout_b) = run_cli_cmd(cli_bin, &bob_dir, &["keygen", BOB_ADDR, &n_b_str], &[]);
    let _ = std::fs::remove_file(bob_dir.join("coins"));
    assert_eq!(code_b, Some(0), "keygen bob failed with exit code {code_b:?}");
    assert!(
        stdout_b.is_empty(),
        "keygen bob wrote non-empty stdout ({} bytes)",
        stdout_b.len()
    );

    // Cross-check assertions: guarantee 100% key preservation against legacy `Setup`.
    assert_eq!(
        std::fs::read(alice_dir.join("public/identity-key")).unwrap(),
        &*s.alice.identity_key().serialize(),
        "keygen alice public/identity-key mismatch"
    );
    assert_eq!(
        std::fs::read(alice_dir.join("public/registration-id")).unwrap(),
        1111u32.to_le_bytes(),
        "keygen alice public/registration-id mismatch"
    );
    assert_eq!(
        std::fs::read(bob_dir.join("public/identity-key")).unwrap(),
        &*s.bob.identity_key().serialize(),
        "keygen bob public/identity-key mismatch"
    );
    assert_eq!(
        std::fs::read(bob_dir.join("public/registration-id")).unwrap(),
        2222u32.to_le_bytes(),
        "keygen bob public/registration-id mismatch"
    );
    assert_eq!(
        std::fs::read(bob_dir.join("public/signed-pre-keys/1")).unwrap(),
        [&1u32.to_le_bytes()[..], &s.spk.public_key.serialize(), &s.spk_sig].concat(),
        "keygen bob public/signed-pre-keys/1 mismatch"
    );
    assert_eq!(
        std::fs::read(bob_dir.join("public/last-resort-kyber-pre-keys/1")).unwrap(),
        [&1u32.to_le_bytes()[..], &s.kpk.public_key.serialize(), &s.kpk_sig].concat(),
        "keygen bob public/last-resort-kyber-pre-keys/1 mismatch"
    );
    if kg.n_b == 1 {
        assert_eq!(
            std::fs::read(bob_dir.join("public/one-time-pre-keys/1")).unwrap(),
            [&1u32.to_le_bytes()[..], &s.opk.as_ref().unwrap().1.public_key.serialize()].concat(),
            "keygen bob public/one-time-pre-keys/1 mismatch"
        );
    }

    // OOB `pinPeerIdentity`: raw-copy `public/identity-key` -> `identities/<peer>`.
    std::fs::copy(
        bob_dir.join("public/identity-key"),
        alice_dir.join("identities").join(BOB_UUID),
    )
    .unwrap();
    std::fs::copy(
        alice_dir.join("public/identity-key"),
        bob_dir.join("identities").join(ALICE_UUID),
    )
    .unwrap();

    (alice_dir, bob_dir)
}

fn copy_bundle_from_public(bob_dir: &Path, bundle_dir: &Path, with_opk: bool) {
    std::fs::create_dir_all(bundle_dir).unwrap();
    std::fs::copy(bob_dir.join("public/identity-key"), bundle_dir.join("identity-key")).unwrap();
    std::fs::copy(bob_dir.join("public/registration-id"), bundle_dir.join("registration-id"))
        .unwrap();
    std::fs::copy(bob_dir.join("public/signed-pre-keys/1"), bundle_dir.join("signed-pre-key"))
        .unwrap();
    std::fs::copy(
        bob_dir.join("public/last-resort-kyber-pre-keys/1"),
        bundle_dir.join("kyber-pre-key"),
    )
    .unwrap();
    if with_opk {
        std::fs::copy(
            bob_dir.join("public/one-time-pre-keys/1"),
            bundle_dir.join("one-time-pre-key"),
        )
        .unwrap();
    }
}

fn write_bundle_blob_to_dir(bundle_dir: &Path, b: &[u8]) {
    std::fs::write(bundle_dir.join("identity-key"), &b[1780..1813]).unwrap();
    std::fs::write(bundle_dir.join("registration-id"), &b[0..4]).unwrap();
    std::fs::write(
        bundle_dir.join("signed-pre-key"),
        [&b[42..46], &b[46..79], &b[79..143]].concat(),
    )
    .unwrap();
    std::fs::write(
        bundle_dir.join("kyber-pre-key"),
        [&b[143..147], &b[147..1716], &b[1716..1780]].concat(),
    )
    .unwrap();
    if b[4] == 1 {
        std::fs::write(bundle_dir.join("one-time-pre-key"), &b[5..42]).unwrap();
    }
}

fn run_cli_cmd(
    cli_bin: &str,
    party_dir: &Path,
    args: &[&str],
    stdin_bytes: &[u8],
) -> (Option<i32>, Vec<u8>) {
    let mut child = Command::new(cli_bin)
        .current_dir(party_dir)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn libsignal-cli");
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(stdin_bytes);
    }
    let out = child.wait_with_output().expect("failed to wait on libsignal-cli");
    let code = out.status.code();
    assert!(
        code != Some(2),
        "libsignal-cli exited 2 (args={args:?}): {}",
        String::from_utf8_lossy(&out.stderr)
    );
    (code, out.stdout)
}

fn run_cli_trace(
    w: &Value,
    s: &Setup,
    kg: &KeygenCoins,
    keygen_mode: bool,
    done: &mut Vec<CallResult>,
    calls: &mut Vec<Value>,
    outside: &mut Vec<String>,
) {
    let cli_bin = std::env::var("LIBSIGNAL_CLI_BIN").expect("LIBSIGNAL_CLI_BIN");
    let workdir = PathBuf::from(
        std::env::var("LIBSIGNAL_CLI_WORKDIR").expect("LIBSIGNAL_CLI_WORKDIR"),
    );
    assert!(
        workdir.components().any(|c| c.as_os_str() == ".lake"),
        "LIBSIGNAL_CLI_WORKDIR must be inside the worktree .lake directory"
    );
    if workdir.exists() {
        std::fs::remove_dir_all(&workdir).unwrap();
    }
    std::fs::create_dir_all(&workdir).unwrap();
    let (alice_dir, bob_dir) = if keygen_mode {
        boot_cli_dirs_via_keygen(&cli_bin, &workdir, s, kg)
    } else {
        provision_cli_dirs(&workdir, s)
    };
    let mut sent: Vec<Vec<u8>> = Vec::new();
    let mut bob_off = false;
    let mut aborted = false;
    let mut pending_leaks = false;

    for (n, c) in w["calls"].as_array().unwrap().iter().enumerate() {
        let entry = c["entry"].as_str().unwrap().to_owned();
        if aborted {
            outside.push(format!("call {n}: trace continues after an aborted CLI run"));
            break;
        }
        if entry == "clear" {
            if pending_leaks {
                outside.push(format!(
                    "call {n}: clear after leak without an intervening CLI run (CliTraces.step)"
                ));
            }
            let who = c.get("who").and_then(Value::as_u64).expect("clear needs who") as u32;
            if who > 1 {
                outside.push(format!("call {n}: invalid caller {who}"));
            } else {
                let (party_dir, peer_addr) = if who == 0 {
                    (&alice_dir, BOB_ADDR)
                } else {
                    (&bob_dir, ALICE_ADDR)
                };
                let _ = std::fs::remove_file(party_dir.join("sessions").join(peer_addr));
                if who == 1 {
                    bob_off = false;
                }
                if keygen_mode {
                    record_clear(who);
                }
            }
            done.push(CallResult { message: None });
            continue;
        }
        if entry == "leak" {
            let who = c.get("who").and_then(Value::as_u64).expect("leak needs who") as u32;
            let leaked = if who > 1 {
                outside.push(format!("call {n}: invalid caller {who}"));
                None
            } else {
                let (party_dir, peer_addr) = if who == 0 {
                    (&alice_dir, BOB_ADDR)
                } else {
                    (&bob_dir, ALICE_ADDR)
                };
                let secret_spec = &c["secret"];
                if secret_spec.as_str() == Some("opk") {
                    if who != 1 {
                        outside.push(format!("call {n}: opk leak caller is not Bob (KeyInDir)"));
                        None
                    } else if let Some((legacy_opk_id, _)) = s.opk {
                        let opk_id = if keygen_mode { 1 } else { legacy_opk_id };
                        read_opk_priv(&bob_dir, opk_id)
                    } else {
                        outside.push(format!("call {n}: opk leak when with_opk is false (KeyInDir)"));
                        None
                    }
                } else {
                    let rec = non_empty_file(&party_dir.join("sessions").join(peer_addr));
                    select_session_leak_secret(rec.as_deref(), secret_spec)
                }
            };
            let returned = if let Some(priv_bytes) = leaked {
                record_leak(who, &priv_bytes);
                pending_leaks = true;
                true
            } else {
                false
            };
            calls.push(json!({"entry": "leak", "who": who, "returned": returned}));
            done.push(CallResult { message: None });
            continue;
        }
        pending_leaks = false;

        let b = c.get("b").map(|x| eval(x, s, done, keygen_mode)).unwrap_or_default();
        let who = c
            .get("who")
            .and_then(Value::as_u64)
            .map(|w| w as u32)
            .unwrap_or(match entry.as_str() {
                "recv" => 1,
                _ => 0,
            });
        let (party_dir, peer_addr, peer_name) = if who == 0 {
            (&alice_dir, BOB_ADDR, BOB_UUID)
        } else {
            (&bob_dir, ALICE_ADDR, ALICE_UUID)
        };
        if who > 1 {
            outside.push(format!("call {n}: invalid caller {who}"));
        }
        if bob_off && who == 1 {
            outside.push(format!("call {n}: Bob called while switched off (BobCallAllowed)"));
        }
        if !dir_files_bounded(party_dir) {
            outside.push(format!("call {n}: caller directory violates FilesBounded"));
        }

        match entry.as_str() {
            "init" => {
                if who != 0 {
                    outside.push(format!("call {n}: init caller is not Alice (DEV-C-ROLES)"));
                }
                if non_empty_file(&party_dir.join("sessions").join(peer_addr)).is_some() {
                    outside.push(format!("call {n}: init while Alice already holds a session"));
                }
                let bundle_dir = party_dir.join("bundle");
                if keygen_mode {
                    let expected_bundle = s.honest_bundle_with_ids(1, 1, 1);
                    if b != expected_bundle {
                        outside.push(format!(
                            "call {n}: init bundle is not bundleFromPublic (ValidCallKeygen)"
                        ));
                        std::fs::create_dir_all(&bundle_dir).unwrap();
                        if b.len() == 1813 {
                            write_bundle_blob_to_dir(&bundle_dir, &b);
                        }
                    } else {
                        copy_bundle_from_public(&bob_dir, &bundle_dir, s.opk.is_some());
                        assert_eq!(
                            read_bundle_blob(&bundle_dir),
                            b,
                            "copy_bundle_from_public bundle blob mismatch"
                        );
                    }
                } else {
                    if b != s.honest_bundle() {
                        outside.push(format!(
                            "call {n}: init bundle is not HonestBundleFiles (DEV-PQS-BUNDLE)"
                        ));
                    }
                    std::fs::create_dir_all(&bundle_dir).unwrap();
                    if b.len() == 1813 {
                        write_bundle_blob_to_dir(&bundle_dir, &b);
                    }
                }
                let run_input = read_bundle_blob(&bundle_dir);
                let coins = draw_coins(192);
                std::fs::write(party_dir.join("coins"), &coins).unwrap();
                let (code, stdout) = run_cli_cmd(&cli_bin, party_dir, &["init", peer_addr, "bundle"], &[]);
                let _ = std::fs::remove_file(party_dir.join("coins"));
                let _ = std::fs::remove_dir_all(&bundle_dir);
                let ok = code == Some(0);
                if code.is_none() {
                    aborted = true;
                }
                record_run(
                    who,
                    json!({"op": "init", "peer_name": peer_name, "peer_device": 1, "bundle": "bundle"}),
                    &run_input,
                    &coins,
                    code,
                    &stdout,
                );
                calls.push(json!({"entry": "init", "who": who, "returned": ok}));
                done.push(CallResult {
                    message: if ok { Some(stdout) } else { None },
                });
            }
            "send" => {
                if non_empty_file(&party_dir.join("sessions").join(peer_addr)).is_none() {
                    outside.push(format!("call {n}: send without an active session"));
                }
                if sent.len() as u64 >= (1u64 << 32) - 1 {
                    outside.push(format!("call {n}: sent count exceeds DEV-TR-NS bound"));
                }
                if b.len() as u64 >= (1u64 << 32) {
                    outside.push(format!("call {n}: send plaintext violates StdinBounded"));
                }
                let coins = draw_coins(64);
                std::fs::write(party_dir.join("coins"), &coins).unwrap();
                let (code, stdout) = run_cli_cmd(&cli_bin, party_dir, &["send", peer_addr], &b);
                let _ = std::fs::remove_file(party_dir.join("coins"));
                let ok = code == Some(0);
                if code.is_none() {
                    aborted = true;
                }
                if ok {
                    if let Some(body) = sent_body(&stdout) {
                        sent.push(body);
                    }
                }
                record_run(
                    who,
                    json!({"op": "send", "peer_name": peer_name, "peer_device": 1}),
                    &b,
                    &coins,
                    code,
                    &stdout,
                );
                calls.push(json!({"entry": "send", "who": who, "returned": ok}));
                done.push(CallResult {
                    message: if ok { Some(stdout) } else { None },
                });
            }
            "recv" => {
                let sess = non_empty_file(&party_dir.join("sessions").join(peer_addr));
                if b.first() == Some(&2) && (b.len() - 1) as u64 >= (1u64 << 32) {
                    outside.push(format!("call {n}: recv whisper body violates StdinBounded"));
                }
                if b.first() != Some(&2) && (b.len() as u64) >= (1u64 << 32) {
                    outside.push(format!("call {n}: recv non-whisper stdin violates StdinBounded"));
                }
                if let Some(pk) = parse_prekey_wire(&b) {
                    if (pk.message().serialized().len() as u64) + 2048 >= (1u64 << 32) {
                        outside.push(format!("call {n}: recv pre-key inner message violates StdinBounded"));
                    }
                }
                let whisper_ok =
                    sess.is_some() && b.first() == Some(&2) && pq_from_honest(&sent, &b[1..]);
                let bob_recv_ok = who == 1
                    && (b.first() != Some(&2) || sess.is_none())
                    && parse_prekey_wire(&b)
                        .map(|pk| pq_from_honest(&sent, pk.message().serialized()))
                        .unwrap_or(true);
                if !whisper_ok && !bob_recv_ok {
                    outside.push(format!(
                        "call {n}: recv violates CliNextCall (neither honest whisper on session nor Bob recv with honest pq_ratchet)"
                    ));
                }
                let pre_key_no_match = who == 1
                    && b.first() != Some(&2)
                    && sess.as_deref().is_some_and(|rec| !promote_match(rec, &b));
                let coins = draw_coins(32);
                std::fs::write(party_dir.join("coins"), &coins).unwrap();
                let (code, stdout) = run_cli_cmd(&cli_bin, party_dir, &["recv", peer_addr], &b);
                let _ = std::fs::remove_file(party_dir.join("coins"));
                let ok = code == Some(0);
                if code.is_none() {
                    aborted = true;
                }
                if ok && pre_key_no_match {
                    bob_off = true;
                }
                record_run(
                    who,
                    json!({"op": "recv", "peer_name": peer_name, "peer_device": 1}),
                    &b,
                    &coins,
                    code,
                    &stdout,
                );
                calls.push(json!({"entry": "recv", "who": who, "returned": ok}));
                done.push(CallResult {
                    message: if ok { Some(stdout) } else { None },
                });
            }
            other => panic!("unknown CLI entry {other}"),
        }
    }

    if !aborted && pending_leaks {
        outside.push("trailing leak without a following CLI run (CliTraces.step)".to_owned());
    }
    let _ = std::fs::remove_dir_all(&workdir);
}

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: libsignal-bug-harness <witness-inputs.json> [<statement>]");
    let statement = std::env::args().nth(2).unwrap_or_else(|| STMT_COMP_CLI.to_owned());
    let keygen_mode = match statement.as_str() {
        STMT_COMP_CLI => false,
        STMT_COMP_CLI_KEYGEN => true,
        _ => panic!("unknown statement {statement}"),
    };
    let w: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let with_opk = w.get("with_opk").and_then(Value::as_bool).unwrap_or(false);
    let (s, kg) = make_setup(w["setup_seed"].as_u64().unwrap(), with_opk);
    HOOK_STATE.with(|h| h.set(w["rng_seed"].as_u64().unwrap()));

    let mut done: Vec<CallResult> = Vec::new();
    let mut calls = Vec::new();
    let mut outside = Vec::new();
    run_cli_trace(&w, &s, &kg, keygen_mode, &mut done, &mut calls, &mut outside);

    let events: Vec<Value> = EVENTS.with(|e| e.borrow().clone());
    // The Kyber ciphertexts (without type byte) of the pre-key messages Bob received: protobuf
    // field 8 of `PreKeySignalMessage`, `0x42 0xa1 0x0c` (length 1569), then type byte `0x08`.
    let mut kyber_cts = Vec::new();
    for ev in &events {
        if ev["kind"] == "run" && ev["cmd"]["op"] == "recv" {
            let b = unhex(ev["input"].as_str().unwrap());
            if b.first() == Some(&3) {
                if let Some(at) = b.windows(4).position(|w| w == [0x42, 0xa1, 0x0c, 0x08]) {
                    kyber_cts.push(b[at + 4..at + 4 + 1568].to_vec());
                }
            }
        }
    }
    let kyber_pk = s.kpk.public_key.serialize();
    let mut setup_json = json!({
        "alice_id": hex(&s.alice.private_key().serialize()),
        "bob_id": hex(&s.bob.private_key().serialize()),
        "spk": hex(&s.spk.private_key.serialize()),
        "spk_sig": hex(&s.spk_sig),
        "kyber_pk": hex(&kyber_pk[1..]),
        "kyber_pk_sig": hex(&s.kpk_sig),
        "kyber_sec": hex(&s.kpk.secret_key.serialize()),
        "reg_id_a": s.reg_a, "reg_id_b": s.reg_b, "spk_id": s.spk_id, "kpk_id": s.kpk_id,
    });
    if let Some((opk_id, ref opk)) = s.opk {
        let obj = setup_json.as_object_mut().unwrap();
        obj.insert("with_opk".to_owned(), json!(true));
        obj.insert("opk_id".to_owned(), json!(opk_id));
        obj.insert("opk".to_owned(), json!(hex(&opk.private_key.serialize())));
    }
    let mut out = json!({
        "setup": setup_json,
        "kyber_cts": kyber_cts.iter().map(|c| hex(c)).collect::<Vec<_>>(),
        "events": events,
        "calls": calls,
        "outside_statement": outside,
    });
    if keygen_mode {
        out.as_object_mut().unwrap().insert(
            "keygen".to_owned(),
            json!({
                "n_a": kg.n_a,
                "n_b": kg.n_b,
                "coins_a": hex(&kg.coins_a),
                "coins_b": hex(&kg.coins_b),
            }),
        );
    }
    println!("{out}");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn encode_varint(mut v: usize) -> Vec<u8> {
        let mut out = Vec::new();
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
        out
    }

    fn pb_u32(tag: usize, v: u32) -> Vec<u8> {
        if v == 0 {
            return Vec::new();
        }
        let mut out = encode_varint(tag << 3);
        out.extend_from_slice(&encode_varint(v as usize));
        out
    }

    fn pb_bytes(tag: usize, bs: &[u8]) -> Vec<u8> {
        if bs.is_empty() {
            return Vec::new();
        }
        pb_msg(tag, bs)
    }

    fn pb_msg(tag: usize, body: &[u8]) -> Vec<u8> {
        let mut out = encode_varint((tag << 3) | 2);
        out.extend_from_slice(&encode_varint(body.len()));
        out.extend_from_slice(body);
        out
    }

    fn encode_chain(
        ratchet_pub: &[u8],
        ratchet_priv: &[u8],
        chain_key: Option<(u32, &[u8])>,
        message_keys: &[(u32, &[u8])],
    ) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&pb_bytes(1, ratchet_pub));
        out.extend_from_slice(&pb_bytes(2, ratchet_priv));
        if let Some((idx, key)) = chain_key {
            let mut ck = pb_u32(1, idx);
            ck.extend_from_slice(&pb_bytes(2, key));
            out.extend_from_slice(&pb_msg(3, &ck));
        }
        for &(idx, seed) in message_keys {
            let mut mk = pb_u32(1, idx);
            mk.extend_from_slice(&pb_bytes(5, seed));
            out.extend_from_slice(&pb_msg(4, &mk));
        }
        out
    }

    #[test]
    fn session_record_key_in_record_leak_selectors() {
        let (s, _) = make_setup(4242, false);
        let root_key = [0x11u8; 32];
        let send_priv = [0x22u8; 32];
        let send_ck = [0x33u8; 32];
        let recv0_ck = [0x44u8; 32];
        let recv1_priv = [0x55u8; 32];
        let recv1_ck = [0x66u8; 32];
        let seed_ctr0 = [0x77u8; 32];
        let seed_ctr7 = [0x88u8; 32];
        let spqr_state = [0x99u8; 48];

        let sender_chain = encode_chain(
            &s.spk.public_key.serialize(),
            &send_priv,
            Some((2, &send_ck)),
            &[],
        );
        // `index == 0` omits field 1 in proto3 (`SessionRecord.lean:65`); `index == 7` encodes field 1.
        let recv_chain0 = encode_chain(
            &s.spk.public_key.serialize(),
            &[],
            Some((1, &recv0_ck)),
            &[(0, &seed_ctr0), (7, &seed_ctr7)],
        );
        let recv_chain1 = encode_chain(
            &s.spk.public_key.serialize(),
            &recv1_priv,
            Some((0, &recv1_ck)),
            &[],
        );

        let mut cur = Vec::new();
        cur.extend_from_slice(&pb_u32(1, 4));
        cur.extend_from_slice(&pb_bytes(2, &s.bob.identity_key().serialize()));
        cur.extend_from_slice(&pb_bytes(3, &s.alice.identity_key().serialize()));
        cur.extend_from_slice(&pb_bytes(4, &root_key));
        cur.extend_from_slice(&pb_msg(6, &sender_chain));
        cur.extend_from_slice(&pb_msg(7, &recv_chain0));
        cur.extend_from_slice(&pb_msg(7, &recv_chain1));
        cur.extend_from_slice(&pb_u32(10, s.reg_a));
        cur.extend_from_slice(&pb_u32(11, s.reg_b));
        cur.extend_from_slice(&pb_bytes(15, &spqr_state));
        let rec = pb_msg(1, &cur);

        assert!(single_session(&rec));

        // `spqr` selector forms
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("spqr")),
            Some(spqr_state.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"spqr": true})),
            Some(spqr_state.to_vec())
        );

        // `chain_key` selector forms (sender + receiver chains)
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("chain_key")),
            Some(send_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("sender_chain_key")),
            Some(send_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"chain_key": "sender"})),
            Some(send_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"chain_key": 0})),
            Some(recv0_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"chain_key": {"recv": 1}})),
            Some(recv1_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"recv_chain_key": 1})),
            Some(recv1_ck.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"chain_key": 2})),
            None
        );

        // `message_keys` selector forms (positional + proto3 counter=0 omitted varint + counter=7)
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("message_keys")),
            Some(seed_ctr0.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"message_keys": 0})),
            Some(seed_ctr0.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"message_keys": 1})),
            Some(seed_ctr7.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(
                Some(&rec),
                &json!({"message_keys": {"chain": 0, "counter": 0}})
            ),
            Some(seed_ctr0.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(
                Some(&rec),
                &json!({"message_keys": {"chain": 0, "index": 7}})
            ),
            Some(seed_ctr7.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(
                Some(&rec),
                &json!({"message_keys": {"chain": 0, "counter": 99}})
            ),
            None
        );

        // `recv_chain_priv`, `root_key`, and `sender_chain_priv`
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"recv_chain_priv": 0})),
            None
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!({"recv_chain_priv": 1})),
            Some(recv1_priv.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("root_key")),
            Some(root_key.to_vec())
        );
        assert_eq!(
            select_session_leak_secret(Some(&rec), &json!("sender_chain_priv")),
            Some(send_priv.to_vec())
        );
    }

    #[test]
    fn pq_from_honest_ignores_non_v3_v4_version_nibble() {
        let mut fake_low_nibble_v4 = vec![0x04u8; 32];
        fake_low_nibble_v4[1] = 0x2a;
        assert!(pq_from_honest(&[], &fake_low_nibble_v4));
    }

    struct TapeCoinsRng<'a>(&'a [u8]);

    impl rand_core::RngCore for TapeCoinsRng<'_> {
        fn next_u32(&mut self) -> u32 {
            let mut b = [0u8; 4];
            self.fill_bytes(&mut b);
            u32::from_le_bytes(b)
        }
        fn next_u64(&mut self) -> u64 {
            let mut b = [0u8; 8];
            self.fill_bytes(&mut b);
            u64::from_le_bytes(b)
        }
        fn fill_bytes(&mut self, dst: &mut [u8]) {
            let take = dst.len().min(self.0.len());
            dst[..take].copy_from_slice(&self.0[..take]);
            dst[take..].fill(0);
            self.0 = &self.0[take..];
        }
    }
    impl rand_core::CryptoRng for TapeCoinsRng<'_> {}

    fn assert_clamped(k: &[u8]) {
        assert_eq!(k.len(), 32);
        assert_eq!(k[0] & 7, 0);
        assert_eq!(k[31] & 128, 0);
        assert_eq!(k[31] & 64, 64);
    }

    #[test]
    fn keygen_coins_key_preserving_slices() {
        use rand_core::RngCore;
        for (seed, with_opk) in [(23209u64, false), (23209u64, true), (7003u64, false)] {
            let (s, kg) = make_setup(seed, with_opk);
            assert_eq!(kg.n_a, 0);
            assert_eq!(kg.n_b, u32::from(with_opk));
            assert_eq!(kg.coins_a.len(), 452);
            assert_eq!(kg.coins_b.len(), 452 + 352 * usize::from(with_opk));

            assert_eq!(&kg.coins_a[0..32], &*s.alice.private_key().serialize());
            assert_clamped(&kg.coins_a[0..32]);
            assert_eq!(&kg.coins_a[32..36], &1111u32.to_le_bytes());

            assert_eq!(&kg.coins_b[0..32], &*s.bob.private_key().serialize());
            assert_clamped(&kg.coins_b[0..32]);
            assert_eq!(&kg.coins_b[32..36], &2222u32.to_le_bytes());
            assert_eq!(&kg.coins_b[36..68], &*s.spk.private_key.serialize());
            assert_clamped(&kg.coins_b[36..68]);
            for j in 0..64 {
                assert_eq!(&kg.coins_b[132 + 4 * j + 1..132 + 4 * j + 4], &[0u8; 3]);
            }
            if with_opk {
                let opk_kp = &s.opk.as_ref().unwrap().1;
                assert_eq!(&kg.coins_b[452..484], &*opk_kp.private_key.serialize());
                assert_clamped(&kg.coins_b[452..484]);
            }

            // Replay exact `cli/src/lib.rs::keygen` draw sequence over `coins_a` and `coins_b`.
            let mut rng_a = TapeCoinsRng(&kg.coins_a);
            let id_a = IdentityKeyPair::generate(&mut rng_a);
            let reg_a = rng_a.next_u32();
            assert_eq!(&*id_a.identity_key().serialize(), &*s.alice.identity_key().serialize());
            assert_eq!(reg_a, 1111);

            let mut rng_b = TapeCoinsRng(&kg.coins_b);
            let id_b = IdentityKeyPair::generate(&mut rng_b);
            let reg_b = rng_b.next_u32();
            let spk_b = KeyPair::generate(&mut rng_b);
            let spk_sig_b =
                id_b.private_key().calculate_signature(&spk_b.public_key.serialize(), &mut rng_b).unwrap();
            let kpk_b = kem::KeyPair::generate(kem::KeyType::Kyber1024, &mut rng_b);
            let kpk_sig_b =
                id_b.private_key().calculate_signature(&kpk_b.public_key.serialize(), &mut rng_b).unwrap();
            assert_eq!(&*id_b.identity_key().serialize(), &*s.bob.identity_key().serialize());
            assert_eq!(reg_b, 2222);
            assert_eq!(&*spk_b.public_key.serialize(), &*s.spk.public_key.serialize());
            assert_eq!(&*spk_sig_b, s.spk_sig.as_slice());
            assert_eq!(&*kpk_b.public_key.serialize(), &*s.kpk.public_key.serialize());
            assert_eq!(&*kpk_b.secret_key.serialize(), &*s.kpk.secret_key.serialize());
            assert_eq!(&*kpk_sig_b, s.kpk_sig.as_slice());
            if with_opk {
                let opk_b = KeyPair::generate(&mut rng_b);
                assert_eq!(
                    &*opk_b.public_key.serialize(),
                    &*s.opk.as_ref().unwrap().1.public_key.serialize()
                );
                let ot_kpk = kem::KeyPair::generate(kem::KeyType::Kyber1024, &mut rng_b);
                let _ot_sig = id_b
                    .private_key()
                    .calculate_signature(&ot_kpk.public_key.serialize(), &mut rng_b)
                    .unwrap();
            }
            assert!(rng_b.0.is_empty(), "keygen bob tape must be consumed completely");

            let b_kg = s.honest_bundle_with_ids(1, 1, 1);
            assert_eq!(b_kg.len(), 1813);
            assert_eq!(&b_kg[42..46], &1u32.to_le_bytes());
            assert_eq!(&b_kg[143..147], &1u32.to_le_bytes());
            if with_opk {
                assert_eq!(b_kg[4], 1);
                assert_eq!(&b_kg[5..9], &1u32.to_le_bytes());
            } else {
                assert_eq!(b_kg[4], 0);
            }
        }
    }
}
