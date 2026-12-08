/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.Pqxdh.Security.Auth.Game

/-!
# Native boundary bit codecs for the PQXDH games and assumptions

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Read this file in full. It imports only
`BitCodec.lean` and the PQXDH game/assumption definitions, and nothing from
`Proofs/ReductionDsl/`.

The word-RAM PQXDH statements (`Pqxdh/Security/HeadlineClean.lean`,
`Composition/HeadlineClean.lean`, `LibsignalCli/HeadlineKeygenClean.lean`) read the adversary's
game queries, write the game answers, and issue the reduction's assumption-oracle queries as bit
strings. This file fixes those bit strings: one `BitCodec` instance per native type, defined
structurally.

* Fixed-shape data (`UInt32`, `DRKey`, `MessageKeys`, `PreKeyBundleInput`, `HandshakeHdr`,
  `PreKeyMsg`): the fields in declaration order, each with its own codec.
* Inductive types (`SessionId`, `KeyIndQuery`, `KeyIndResponse`, `AuthQuery`, `AuthResponse`,
  `PrimQuery`, `SigQuery`, `PrfMsgKeysQuery`, `PrfHmacQuery`): the constructor index as a `Nat`,
  then the constructor's fields in declaration order.
* Query/answer pairs of the assumption oracles (`primSpec`, `sigOracleSpec`, `gapDhOracleSpec`,
  `prfMsgKeysSpec`, `prfHmacSpec`): the query, then the answer at the query's answer type.

Each codec depends only on the value it encodes, so it cannot smuggle secrets or computation into a
reduction; for example, a `Bytes` value of `k` bytes encodes in `9k + 1` bits.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.NativeCodecs

open MainSecurity (BitCodec)
open OracleComp OracleSpec

/-- Encode with the instance of the argument's type. -/
abbrev enc {α : Type} [BitCodec α] (x : α) : List Bool := BitCodec.encode x

/-- Decode a value of type `α` from a prefix. -/
abbrev dec (α : Type) [BitCodec α] (bs : List Bool) : Option (α × List Bool) := BitCodec.decode bs

/-! ## Fixed-shape data -/

/-- Non-instance compatibility codec for `UInt32` matching the canonical global
`MainSecurity.instBitCodecUInt32` (`BitCodec.lean`) definitionally (`rfl`), kept non-instance so
only one global `BitCodec UInt32` instance exists in the transitive closure. -/
@[instance_reducible] def instBitCodecUInt32 : BitCodec UInt32 where
  encode x := enc x.toBitVec
  decode bs := (dec (BitVec 32) bs).map fun (v, r) => (UInt32.ofBitVec v, r)

instance instBitCodecDRKey : BitCodec DRKey where
  encode k := enc k.rootKey ++ enc k.chainKey ++ enc k.pqrKey
  decode bs := do
    let (a, r) ← dec Bytes bs
    let (b, r) ← dec Bytes r
    let (c, r) ← dec Bytes r
    some (⟨a, b, c⟩, r)

instance instBitCodecMessageKeys : BitCodec MessageKeys where
  encode k := enc k.cipherKey ++ enc k.macKey ++ enc k.iv
  decode bs := do
    let (a, r) ← dec Bytes bs
    let (b, r) ← dec Bytes r
    let (c, r) ← dec Bytes r
    some (⟨a, b, c⟩, r)

instance instBitCodecPreKeyBundleInput : BitCodec PreKeyBundleInput where
  encode x := enc x.ikB ++ enc x.spkId ++ enc x.spkB ++ enc x.spkSig ++ enc x.opkB? ++
    enc x.pqspkId ++ enc x.pqspkB ++ enc x.pqspkSig
  decode bs := do
    let (ikB, r) ← dec Bytes bs
    let (spkId, r) ← dec UInt32 r
    let (spkB, r) ← dec Bytes r
    let (spkSig, r) ← dec Bytes r
    let (opkB?, r) ← dec (Option (UInt32 × Bytes)) r
    let (pqspkId, r) ← dec UInt32 r
    let (pqspkB, r) ← dec Bytes r
    let (pqspkSig, r) ← dec Bytes r
    some (⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩, r)

instance instBitCodecHandshakeHdr : BitCodec HandshakeHdr where
  encode h := enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++ enc h.pqspkId ++
    enc h.kemCt
  decode bs := do
    let (ikAPk, r) ← dec Bytes bs
    let (ekAPk, r) ← dec Bytes r
    let (spkId, r) ← dec UInt32 r
    let (opkId?, r) ← dec (Option UInt32) r
    let (pqspkId, r) ← dec UInt32 r
    let (kemCt, r) ← dec Bytes r
    some (⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩, r)

instance instBitCodecPreKeyMsg : BitCodec PreKeyMsg where
  encode m := enc m.hdr ++ enc m.ephAPk ++ enc m.pqRatchetMsg ++ enc m.aeadCt
  decode bs := do
    let (hdr, r) ← dec HandshakeHdr bs
    let (ephAPk, r) ← dec Bytes r
    let (pq, r) ← dec Bytes r
    let (ct, r) ← dec Bytes r
    some (⟨hdr, ephAPk, pq, ct⟩, r)

/-! ## Game queries and answers -/

instance instBitCodecSessionId (S : Setup) : BitCodec (SessionId S) where
  encode
    | .sendOPK u i => enc (0 : Nat) ++ enc u ++ enc i
    | .sendNoOPK u i => enc (1 : Nat) ++ enc u ++ enc i
    | .recvOPK k j o => enc (2 : Nat) ++ enc k ++ enc j ++ enc o
    | .recvNoOPK k j l => enc (3 : Nat) ++ enc k ++ enc j ++ enc l
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_opk) r
        some (.sendOPK u i, r)
    | 1 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_no_opk) r
        some (.sendNoOPK u i, r)
    | 2 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (o, r) ← dec (Fin S.N_opk) r
        some (.recvOPK k j o, r)
    | 3 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (l, r) ← dec (Fin S.N_no_opk) r
        some (.recvNoOPK k j l, r)
    | _ => none

instance instBitCodecKeyIndQuery (S : Setup) : BitCodec (KeyIndQuery S) where
  encode
    | .initPrin u => enc (0 : Nat) ++ enc u
    | .corruptIK u => enc (1 : Nat) ++ enc u
    | .genSPK u j => enc (2 : Nat) ++ enc u ++ enc j
    | .genOPK u j o => enc (3 : Nat) ++ enc u ++ enc j ++ enc o
    | .initiateOPK u i b => enc (4 : Nat) ++ enc u ++ enc i ++ enc b
    | .initiateNoOPK u i b => enc (5 : Nat) ++ enc u ++ enc i ++ enc b
    | .acceptOPK k j o h => enc (6 : Nat) ++ enc k ++ enc j ++ enc o ++ enc h
    | .acceptNoOPK k j l h => enc (7 : Nat) ++ enc k ++ enc j ++ enc l ++ enc h
    | .testSession sid => enc (8 : Nat) ++ enc sid
    | .roQuery s => enc (9 : Nat) ++ enc s
    | .revealDhSecrets => enc (10 : Nat)
    | .revealSessionKey sid => enc (11 : Nat) ++ enc sid
    | .registerKey sk => enc (12 : Nat) ++ enc sk
    | .revealSpkSk u j => enc (13 : Nat) ++ enc u ++ enc j
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => do let (u, r) ← dec (Fin S.N_id) r; some (.initPrin u, r)
    | 1 => do let (u, r) ← dec (Fin S.N_id) r; some (.corruptIK u, r)
    | 2 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        some (.genSPK u j, r)
    | 3 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (o, r) ← dec (Fin S.N_opk) r
        some (.genOPK u j o, r)
    | 4 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_opk) r
        let (b, r) ← dec PreKeyBundleInput r
        some (.initiateOPK u i b, r)
    | 5 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_no_opk) r
        let (b, r) ← dec PreKeyBundleInput r
        some (.initiateNoOPK u i b, r)
    | 6 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (o, r) ← dec (Fin S.N_opk) r
        let (h, r) ← dec HandshakeHdr r
        some (.acceptOPK k j o h, r)
    | 7 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (l, r) ← dec (Fin S.N_no_opk) r
        let (h, r) ← dec HandshakeHdr r
        some (.acceptNoOPK k j l h, r)
    | 8 => do let (sid, r) ← dec (SessionId S) r; some (.testSession sid, r)
    | 9 => do let (s, r) ← dec Bytes r; some (.roQuery s, r)
    | 10 => some (.revealDhSecrets, r)
    | 11 => do let (sid, r) ← dec (SessionId S) r; some (.revealSessionKey sid, r)
    | 12 => do let (sk, r) ← dec Bytes r; some (.registerKey sk, r)
    | 13 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        some (.revealSpkSk u j, r)
    | _ => none

instance instBitCodecKeyIndResponse : BitCodec KeyIndResponse where
  encode
    | .noneResp => enc (0 : Nat)
    | .initPrinResp a b => enc (1 : Nat) ++ enc a ++ enc b
    | .pkResp pk => enc (2 : Nat) ++ enc pk
    | .corrResp a b => enc (3 : Nat) ++ enc a ++ enc b
    | .bundleResp b => enc (4 : Nat) ++ enc b
    | .hdrResp h => enc (5 : Nat) ++ enc h
    | .initUnfreshResp k h => enc (6 : Nat) ++ enc k ++ enc h
    | .acceptFreshResp => enc (7 : Nat)
    | .drKeyResp k => enc (8 : Nat) ++ enc k
    | .dhSecretsResp a b c d => enc (9 : Nat) ++ enc a ++ enc b ++ enc c ++ enc d
    | .spkSkResp sk => enc (10 : Nat) ++ enc sk
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => some (.noneResp, r)
    | 1 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.initPrinResp a b, r)
    | 2 => do let (pk, r) ← dec Bytes r; some (.pkResp pk, r)
    | 3 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.corrResp a b, r)
    | 4 => do let (b, r) ← dec PreKeyBundleInput r; some (.bundleResp b, r)
    | 5 => do let (h, r) ← dec HandshakeHdr r; some (.hdrResp h, r)
    | 6 => do
        let (k, r) ← dec DRKey r
        let (h, r) ← dec HandshakeHdr r
        some (.initUnfreshResp k h, r)
    | 7 => some (.acceptFreshResp, r)
    | 8 => do let (k, r) ← dec DRKey r; some (.drKeyResp k, r)
    | 9 => do
        let (a, r) ← dec (List Bytes) r
        let (b, r) ← dec (List Bytes) r
        let (c, r) ← dec (List Bytes) r
        let (d, r) ← dec (List Bytes) r
        some (.dhSecretsResp a b c d, r)
    | 10 => do let (sk, r) ← dec Bytes r; some (.spkSkResp sk, r)
    | _ => none

instance instBitCodecAuthQuery (S : Setup) : BitCodec (AuthQuery S) where
  encode
    | .initPrin u => enc (0 : Nat) ++ enc u
    | .corruptIK u => enc (1 : Nat) ++ enc u
    | .genSPK u j => enc (2 : Nat) ++ enc u ++ enc j
    | .genOPK u j o => enc (3 : Nat) ++ enc u ++ enc j ++ enc o
    | .sendOPK u i b m0 m1 => enc (4 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1
    | .sendNoOPK u i b m0 m1 => enc (5 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1
    | .recvOPK k j o m => enc (6 : Nat) ++ enc k ++ enc j ++ enc o ++ enc m
    | .recvNoOPK k j l m => enc (7 : Nat) ++ enc k ++ enc j ++ enc l ++ enc m
    | .roQuery s => enc (8 : Nat) ++ enc s
    | .roRootQuery rk dh => enc (9 : Nat) ++ enc rk ++ enc dh
    | .revealDhSecrets => enc (10 : Nat)
    | .registerKey sk => enc (11 : Nat) ++ enc sk
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => do let (u, r) ← dec (Fin S.N_id) r; some (.initPrin u, r)
    | 1 => do let (u, r) ← dec (Fin S.N_id) r; some (.corruptIK u, r)
    | 2 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        some (.genSPK u j, r)
    | 3 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (o, r) ← dec (Fin S.N_opk) r
        some (.genOPK u j o, r)
    | 4 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_opk) r
        let (b, r) ← dec PreKeyBundleInput r
        let (m0, r) ← dec Bytes r
        let (m1, r) ← dec Bytes r
        some (.sendOPK u i b m0 m1, r)
    | 5 => do
        let (u, r) ← dec (Fin S.N_id) r
        let (i, r) ← dec (Fin S.N_send_no_opk) r
        let (b, r) ← dec PreKeyBundleInput r
        let (m0, r) ← dec Bytes r
        let (m1, r) ← dec Bytes r
        some (.sendNoOPK u i b m0 m1, r)
    | 6 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (o, r) ← dec (Fin S.N_opk) r
        let (m, r) ← dec PreKeyMsg r
        some (.recvOPK k j o m, r)
    | 7 => do
        let (k, r) ← dec (Fin S.N_id) r
        let (j, r) ← dec (Fin S.N_recv) r
        let (l, r) ← dec (Fin S.N_no_opk) r
        let (m, r) ← dec PreKeyMsg r
        some (.recvNoOPK k j l m, r)
    | 8 => do let (s, r) ← dec Bytes r; some (.roQuery s, r)
    | 9 => do
        let (rk, r) ← dec Bytes r
        let (dh, r) ← dec Bytes r
        some (.roRootQuery rk dh, r)
    | 10 => some (.revealDhSecrets, r)
    | 11 => do let (sk, r) ← dec Bytes r; some (.registerKey sk, r)
    | _ => none

instance instBitCodecAuthResponse : BitCodec AuthResponse where
  encode
    | .noneResp => enc (0 : Nat)
    | .initPrinResp a b => enc (1 : Nat) ++ enc a ++ enc b
    | .pkResp pk => enc (2 : Nat) ++ enc pk
    | .corrResp a b => enc (3 : Nat) ++ enc a ++ enc b
    | .bundleResp b => enc (4 : Nat) ++ enc b
    | .sendFreshResp m => enc (5 : Nat) ++ enc m
    | .sendUnfreshResp k rk ck m => enc (6 : Nat) ++ enc k ++ enc rk ++ enc ck ++ enc m
    | .recvHonestResp => enc (7 : Nat)
    | .recvUnfreshResp k rk ck pt => enc (8 : Nat) ++ enc k ++ enc rk ++ enc ck ++ enc pt
    | .drKeyResp k => enc (9 : Nat) ++ enc k
    | .rootKdfResp rk ck => enc (10 : Nat) ++ enc rk ++ enc ck
    | .dhSecretsResp a b c d => enc (11 : Nat) ++ enc a ++ enc b ++ enc c ++ enc d
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => some (.noneResp, r)
    | 1 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.initPrinResp a b, r)
    | 2 => do let (pk, r) ← dec Bytes r; some (.pkResp pk, r)
    | 3 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.corrResp a b, r)
    | 4 => do let (b, r) ← dec PreKeyBundleInput r; some (.bundleResp b, r)
    | 5 => do let (m, r) ← dec PreKeyMsg r; some (.sendFreshResp m, r)
    | 6 => do
        let (k, r) ← dec DRKey r
        let (rk, r) ← dec Bytes r
        let (ck, r) ← dec Bytes r
        let (m, r) ← dec PreKeyMsg r
        some (.sendUnfreshResp k rk ck m, r)
    | 7 => some (.recvHonestResp, r)
    | 8 => do
        let (k, r) ← dec DRKey r
        let (rk, r) ← dec Bytes r
        let (ck, r) ← dec Bytes r
        let (pt, r) ← dec Bytes r
        some (.recvUnfreshResp k rk ck pt, r)
    | 9 => do let (k, r) ← dec DRKey r; some (.drKeyResp k, r)
    | 10 => do
        let (rk, r) ← dec Bytes r
        let (ck, r) ← dec Bytes r
        some (.rootKdfResp rk ck, r)
    | 11 => do
        let (a, r) ← dec (List Bytes) r
        let (b, r) ← dec (List Bytes) r
        let (c, r) ← dec (List Bytes) r
        let (d, r) ← dec (List Bytes) r
        some (.dhSecretsResp a b c d, r)
    | _ => none

/-! ## Assumption-oracle queries and query/answer pairs -/

instance instBitCodecPrimQuery : BitCodec PrimQuery where
  encode
    | .x25519 sk pk => enc (0 : Nat) ++ enc sk ++ enc pk
    | .x25519Base sk => enc (1 : Nat) ++ enc sk
    | .isCanonical pk => enc (2 : Nat) ++ enc pk
    | .pow8 pk => enc (3 : Nat) ++ enc pk
    | .sigPkGen sk => enc (4 : Nat) ++ enc sk
    | .sigSign sk m r => enc (5 : Nat) ++ enc sk ++ enc m ++ enc r
    | .sigVerify pk m s => enc (6 : Nat) ++ enc pk ++ enc m ++ enc s
    | .kemKeyGen s => enc (7 : Nat) ++ enc s
    | .kemEncaps pk c => enc (8 : Nat) ++ enc pk ++ enc c
    | .kemDecaps sk ct => enc (9 : Nat) ++ enc sk ++ enc ct
    | .hkdfDerive96 ikm => enc (10 : Nat) ++ enc ikm
    | .rootCreateChain rk dh => enc (11 : Nat) ++ enc rk ++ enc dh
    | .chainKdfSeed ck => enc (12 : Nat) ++ enc ck
    | .chainKdfNext ck => enc (13 : Nat) ++ enc ck
    | .spqrInitSend p c => enc (14 : Nat) ++ enc p ++ enc c
    | .spqrInitRecv p m => enc (15 : Nat) ++ enc p ++ enc m
    | .deriveMsgKeys s salt? => enc (16 : Nat) ++ enc s ++ enc salt?
    | .aeadEnc mk ad pt => enc (17 : Nat) ++ enc mk ++ enc ad ++ enc pt
    | .aeadDec mk ad ct => enc (18 : Nat) ++ enc mk ++ enc ad ++ enc ct
  decode bs := do
    let (t, r) ← dec Nat bs
    match t with
    | 0 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.x25519 a b, r)
    | 1 => do let (a, r) ← dec Bytes r; some (.x25519Base a, r)
    | 2 => do let (a, r) ← dec Bytes r; some (.isCanonical a, r)
    | 3 => do let (a, r) ← dec Bytes r; some (.pow8 a, r)
    | 4 => do let (a, r) ← dec Bytes r; some (.sigPkGen a, r)
    | 5 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        let (c, r) ← dec Bytes r
        some (.sigSign a b c, r)
    | 6 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        let (c, r) ← dec Bytes r
        some (.sigVerify a b c, r)
    | 7 => do let (a, r) ← dec Bytes r; some (.kemKeyGen a, r)
    | 8 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.kemEncaps a b, r)
    | 9 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.kemDecaps a b, r)
    | 10 => do let (a, r) ← dec Bytes r; some (.hkdfDerive96 a, r)
    | 11 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.rootCreateChain a b, r)
    | 12 => do let (a, r) ← dec Bytes r; some (.chainKdfSeed a, r)
    | 13 => do let (a, r) ← dec Bytes r; some (.chainKdfNext a, r)
    | 14 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.spqrInitSend a b, r)
    | 15 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.spqrInitRecv a b, r)
    | 16 => do
        let (a, r) ← dec Bytes r
        let (b, r) ← dec (Option Bytes) r
        some (.deriveMsgKeys a b, r)
    | 17 => do
        let (mk, r) ← dec MessageKeys r
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.aeadEnc mk a b, r)
    | 18 => do
        let (mk, r) ← dec MessageKeys r
        let (a, r) ← dec Bytes r
        let (b, r) ← dec Bytes r
        some (.aeadDec mk a b, r)
    | _ => none

/-- Native codec of the answer to primitive query `q` (its `primSpec` answer type). -/
instance instBitCodecPrimAnswer (q : PrimQuery) : BitCodec (primSpec q) :=
  match q with
  | .x25519 _ _ => inferInstanceAs (BitCodec Bytes)
  | .x25519Base _ => inferInstanceAs (BitCodec Bytes)
  | .isCanonical _ => inferInstanceAs (BitCodec Bool)
  | .pow8 _ => inferInstanceAs (BitCodec Bytes)
  | .sigPkGen _ => inferInstanceAs (BitCodec Bytes)
  | .sigSign _ _ _ => inferInstanceAs (BitCodec Bytes)
  | .sigVerify _ _ _ => inferInstanceAs (BitCodec Bool)
  | .kemKeyGen _ => inferInstanceAs (BitCodec (Bytes × Bytes))
  | .kemEncaps _ _ => inferInstanceAs (BitCodec (Option (Bytes × Bytes)))
  | .kemDecaps _ _ => inferInstanceAs (BitCodec (Option Bytes))
  | .hkdfDerive96 _ => inferInstanceAs (BitCodec DRKey)
  | .rootCreateChain _ _ => inferInstanceAs (BitCodec (Bytes × Bytes))
  | .chainKdfSeed _ => inferInstanceAs (BitCodec Bytes)
  | .chainKdfNext _ => inferInstanceAs (BitCodec Bytes)
  | .spqrInitSend _ _ => inferInstanceAs (BitCodec (Option (Bytes × Option Bytes × Bytes)))
  | .spqrInitRecv _ _ => inferInstanceAs (BitCodec (Option (Bytes × Option Bytes)))
  | .deriveMsgKeys _ _ => inferInstanceAs (BitCodec MessageKeys)
  | .aeadEnc _ _ _ => inferInstanceAs (BitCodec Bytes)
  | .aeadDec _ _ _ => inferInstanceAs (BitCodec (Option Bytes))

/-- Query/answer pairs of a single oracle family `spec` whose answer type has a native codec:
the query, then the answer. -/
@[instance_reducible] def sigmaCodec {ι : Type} (spec : OracleSpec ι) [BitCodec ι] [∀ q, BitCodec (spec q)] :
    BitCodec (Σ q : spec.Domain, spec.Range q) where
  encode qa := enc qa.1 ++ enc (α := spec qa.1) qa.2
  decode bs := do
    let (q, r) ← dec ι bs
    let (a, r) ← dec (spec q) r
    some (⟨q, a⟩, r)

instance instBitCodecPrimSigma : BitCodec (Σ q : primSpec.Domain, primSpec.Range q) :=
  sigmaCodec primSpec

instance instBitCodecSigQuery : BitCodec SigQuery where
  encode | .sign m => enc m
  decode bs := (dec Bytes bs).map fun (m, r) => (.sign m, r)

instance instBitCodecSigSigma : BitCodec (Σ q : sigOracleSpec.Domain, sigOracleSpec.Range q) :=
  @sigmaCodec _ sigOracleSpec _ (fun _ => inferInstanceAs (BitCodec Bytes))

instance instBitCodecDdhSigma :
    BitCodec (Σ q : gapDhOracleSpec.Domain, gapDhOracleSpec.Range q) :=
  @sigmaCodec _ gapDhOracleSpec _ (fun _ => inferInstanceAs (BitCodec Bool))

instance instBitCodecPrfMsgKeysQuery : BitCodec PrfMsgKeysQuery where
  encode | .derive s => enc s
  decode bs := (dec (List.Vector UInt8 32) bs).map fun (s, r) => (.derive s, r)

instance instBitCodecPrfMsgKeysSigma :
    BitCodec (Σ q : prfMsgKeysSpec.Domain, prfMsgKeysSpec.Range q) :=
  @sigmaCodec _ prfMsgKeysSpec _ (fun _ => inferInstanceAs (BitCodec MessageKeys))

instance instBitCodecPrfHmacQuery : BitCodec PrfHmacQuery where
  encode | .eval m => enc m
  decode bs := (dec Bytes bs).map fun (m, r) => (.eval m, r)

instance instBitCodecPrfHmacSigma : BitCodec (Σ q : prfHmacSpec.Domain, prfHmacSpec.Range q) :=
  @sigmaCodec _ prfHmacSpec _ (fun _ => inferInstanceAs (BitCodec Bytes))

end SignalPqxdh.NativeCodecs
