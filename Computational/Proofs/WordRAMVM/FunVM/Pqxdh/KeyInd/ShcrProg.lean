/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Pure `FunVM` Program & Wire Schemas for PQXDH `KeyInd` SH-CR Reduction

VM-state-free `FunVM` specification of the 2-stage `KemShCr` reduction
`shcrReductionKeyInd1KeyActiveAt`:
* Canonical `WireSchema`s matching `BitCodec` verbatim: `keyIndQuerySchema`, `keyIndRespSchema`,
  `shcrIn1Schema`, `shcrChSchema`, `shcrIn2Schema`, `shcrOutSchema`.
* `shcrFProg tb? sIdx S b : FProg` combining `avlFns` (`0..4`), `cryptoFns` (`5..32`), SH-CR
  helpers (`33..66`), and the 6 coroutine entry functions (`init`, `handle1`, `onHalt1`, `resume`,
  `handle2`, `finish`).
* Static well-formedness (`shcrFProg_wf`), constant AST size (`shcrFProg_size`), and `Fits w`
  preconditions under `SetupFits32 S` and `RAMWidthOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg

open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndQuery KeyIndResponse PreKeyBundleInput
  QueryBudget SessionId Setup)
open SignalPqxdh.Security.Abstract (SetupFits32 pqxdhAddrBudget)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FBinOp FFunc FProg FStmt FVal FVar WireSchema
  listVarBound)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (decode decode_bytes_eq decode_fin_eq
  decode_list_eq decode_natTagged_eq decode_opt_eq decode_pair_eq decode_uint32_eq
  decode_unit_eq encode encode_bytes_eq encode_fin_eq encode_list_eq encode_natTagged_eq
  encode_opt_eq encode_pair_eq encode_uint32_eq encode_unit_eq)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (HasAvlFns avlFns avlFns_wf_of_hasAvlFns
  avlGetId avlInsertId avlMaxLocals)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (CryptoInstalled bytesPairToFVal
  cryptoFns cryptoFns_size cryptoFns_wf_in drKeySchema drKeyToFVal idBuildSecrets
  idCheckBundleSigs idEncodeEC idEncodeKEM idPow8Eq idPrimIsCanonical idPrimKemDecaps
  idPrimKemEncaps idPrimPow8 idPrimSigSign idPrimX25519 idPrimX25519Base idSampleDRKey96
  idSampleKemKeyGen optToFVal seqList)

/-! ## 1. Canonical `WireSchema`s & `BitCodec` Equivalences -/

@[expose] def preKeyBundleInputSchema : WireSchema :=
  .pair .bytes (.pair .uint32 (.pair .bytes (.pair .bytes
    (.pair (.opt (.pair .uint32 .bytes)) (.pair .uint32 (.pair .bytes .bytes))))))

@[expose] def handshakeHdrSchema : WireSchema :=
  .pair .bytes (.pair .bytes (.pair .uint32 (.pair (.opt .uint32) (.pair .uint32 .bytes))))

@[expose] def sessionIdBranches (S : Setup) : List WireSchema :=
  [ .pair (.fin S.N_id) (.fin S.N_send_opk),
    .pair (.fin S.N_id) (.fin S.N_send_no_opk),
    .pair (.fin S.N_id) (.pair (.fin S.N_recv) (.fin S.N_opk)),
    .pair (.fin S.N_id) (.pair (.fin S.N_recv) (.fin S.N_no_opk)) ]

@[expose] def sessionIdSchema (S : Setup) : WireSchema := .natTagged (sessionIdBranches S)

@[expose] def keyIndQueryBranches (S : Setup) : List WireSchema :=
  [ .fin S.N_id, .fin S.N_id,
    .pair (.fin S.N_id) (.fin S.N_recv),
    .pair (.fin S.N_id) (.pair (.fin S.N_recv) (.fin S.N_opk)),
    .pair (.fin S.N_id) (.pair (.fin S.N_send_opk) preKeyBundleInputSchema),
    .pair (.fin S.N_id) (.pair (.fin S.N_send_no_opk) preKeyBundleInputSchema),
    .pair (.fin S.N_id) (.pair (.fin S.N_recv) (.pair (.fin S.N_opk) handshakeHdrSchema)),
    .pair (.fin S.N_id) (.pair (.fin S.N_recv) (.pair (.fin S.N_no_opk) handshakeHdrSchema)),
    sessionIdSchema S, .bytes, .unit, sessionIdSchema S, .bytes,
    .pair (.fin S.N_id) (.fin S.N_recv) ]

/-- `WireSchema` for `KeyIndQuery S`, matching `SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery`. -/
@[expose] def keyIndQuerySchema (S : Setup) : WireSchema := .natTagged (keyIndQueryBranches S)

@[expose] def keyIndRespBranches : List WireSchema :=
  [ .unit, .pair .bytes .bytes, .bytes, .pair .bytes .bytes, preKeyBundleInputSchema,
    handshakeHdrSchema, .pair drKeySchema handshakeHdrSchema, .unit, drKeySchema,
    .pair (.list .bytes) (.pair (.list .bytes) (.pair (.list .bytes) (.list .bytes))), .bytes ]

/-- `WireSchema` for `KeyIndResponse`, matching `SignalPqxdh.NativeCodecs.instBitCodecKeyIndResponse`. -/
@[expose] def keyIndRespSchema : WireSchema := .natTagged keyIndRespBranches

/-- Stage-1 input schema matching `BitCodec (Bytes × Bytes)` (`(pk, sk)`). -/
@[expose] def shcrIn1Schema : WireSchema := .pair .bytes .bytes
/-- Stage-1 challenge output schema matching `BitCodec Bytes` (`chosenPk`). -/
@[expose] def shcrChSchema : WireSchema := .bytes
/-- Stage-2 input schema matching `BitCodec (Bytes × Bytes)` (`(ss, ct)`). -/
@[expose] def shcrIn2Schema : WireSchema := .pair .bytes .bytes
/-- Stage-2 collision output schema matching `BitCodec Bytes` (`ct'`). -/
@[expose] def shcrOutSchema : WireSchema := .bytes

@[expose] def preKeyBundleToFVal (b : PreKeyBundleInput) : FVal :=
  .tuple [.bytes b.ikB, .tuple [.nat b.spkId.toNat, .tuple [.bytes b.spkB, .tuple [.bytes b.spkSig,
    .tuple [optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) b.opkB?,
      .tuple [.nat b.pqspkId.toNat, .tuple [.bytes b.pqspkB, .bytes b.pqspkSig]]]]]]]

@[expose] def handshakeHdrToFVal (h : HandshakeHdr) : FVal :=
  .tuple [.bytes h.ikAPk, .tuple [.bytes h.ekAPk, .tuple [.nat h.spkId.toNat,
    .tuple [optToFVal (fun x => .nat x.toNat) h.opkId?,
      .tuple [.nat h.pqspkId.toNat, .bytes h.kemCt]]]]]

@[expose] def sessionIdToFVal {S : Setup} : SessionId S → FVal
  | .sendOPK u i => .tagged 0 (.tuple [.nat u.val, .nat i.val])
  | .sendNoOPK u i => .tagged 1 (.tuple [.nat u.val, .nat i.val])
  | .recvOPK k j o => .tagged 2 (.tuple [.nat k.val, .tuple [.nat j.val, .nat o.val]])
  | .recvNoOPK k j l => .tagged 3 (.tuple [.nat k.val, .tuple [.nat j.val, .nat l.val]])

@[expose] def keyIndQueryToFVal {S : Setup} : KeyIndQuery S → FVal
  | .initPrin u => .tagged 0 (.nat u.val)
  | .corruptIK u => .tagged 1 (.nat u.val)
  | .genSPK u j => .tagged 2 (.tuple [.nat u.val, .nat j.val])
  | .genOPK u j o => .tagged 3 (.tuple [.nat u.val, .tuple [.nat j.val, .nat o.val]])
  | .initiateOPK u i b => .tagged 4 (.tuple [.nat u.val, .tuple [.nat i.val, preKeyBundleToFVal b]])
  | .initiateNoOPK u i b => .tagged 5 (.tuple [.nat u.val, .tuple [.nat i.val, preKeyBundleToFVal b]])
  | .acceptOPK k j o h => .tagged 6 (.tuple [.nat k.val, .tuple [.nat j.val, .tuple [.nat o.val, handshakeHdrToFVal h]]])
  | .acceptNoOPK k j l h => .tagged 7 (.tuple [.nat k.val, .tuple [.nat j.val, .tuple [.nat l.val, handshakeHdrToFVal h]]])
  | .testSession sid => .tagged 8 (sessionIdToFVal sid)
  | .roQuery s => .tagged 9 (.bytes s)
  | .revealDhSecrets => .tagged 10 .unit
  | .revealSessionKey sid => .tagged 11 (sessionIdToFVal sid)
  | .registerKey sk => .tagged 12 (.bytes sk)
  | .revealSpkSk u j => .tagged 13 (.tuple [.nat u.val, .nat j.val])

@[expose] def keyIndRespToFVal : KeyIndResponse → FVal
  | .noneResp => .tagged 0 .unit
  | .initPrinResp a b => .tagged 1 (.tuple [.bytes a, .bytes b])
  | .pkResp pk => .tagged 2 (.bytes pk)
  | .corrResp a b => .tagged 3 (.tuple [.bytes a, .bytes b])
  | .bundleResp b => .tagged 4 (preKeyBundleToFVal b)
  | .hdrResp h => .tagged 5 (handshakeHdrToFVal h)
  | .initUnfreshResp k h => .tagged 6 (.tuple [drKeyToFVal k, handshakeHdrToFVal h])
  | .acceptFreshResp => .tagged 7 .unit
  | .drKeyResp k => .tagged 8 (drKeyToFVal k)
  | .dhSecretsResp a b c d =>
      .tagged 9 (.tuple [.list (a.map FVal.bytes),
        .tuple [.list (b.map FVal.bytes),
          .tuple [.list (c.map FVal.bytes), .list (d.map FVal.bytes)]]])
  | .spkSkResp sk => .tagged 10 (.bytes sk)

private theorem encode_pair_direct {sa sb : WireSchema} {va vb : FVal} {ba bb : List Bool}
    (ha : encode sa va = some ba) (hb : encode sb vb = some bb) :
    encode (.pair sa sb) (.tuple [va, vb]) = some (ba ++ bb) := by
  simp only [encode, ha, hb, Option.map_some]

private theorem decode_pair_step {α : Type} [BitCodec α] {sa sb : WireSchema}
    {toA : α → FVal}
    (hA : ∀ bs, decode sa bs = (BitCodec.decode (α := α) bs).map fun (a, r) => (toA a, r))
    (bs : List Bool) :
    decode (.pair sa sb) bs =
      match BitCodec.decode (α := α) bs with
      | none => none
      | some (a, r1) => (decode sb r1).map fun (vb, r2) => (FVal.tuple [toA a, vb], r2) := by
  change (match decode sa bs with
    | none => none
    | some (va, r1) => (decode sb r1).map fun p : FVal × List Bool => (FVal.tuple [va, p.1], p.2)) = _
  rw [hA]; cases BitCodec.decode (α := α) bs <;> rfl

theorem encode_drKey (k : DRKey) :
    encode drKeySchema (drKeyToFVal k) = some (BitCodec.encode k) := by
  have h1 := encode_pair_direct (encode_bytes_eq k.chainKey) (encode_bytes_eq k.pqrKey)
  have h2 := encode_pair_direct (encode_bytes_eq k.rootKey) h1
  simpa only [drKeySchema, drKeyToFVal, BitCodec.encode, SignalPqxdh.NativeCodecs.enc,
    List.append_assoc] using h2

theorem decode_drKey (bs : List Bool) :
    decode drKeySchema bs =
      (BitCodec.decode (α := DRKey) bs).map fun (k, r) => (drKeyToFVal k, r) := by
  have hRhs : BitCodec.decode (α := DRKey) bs =
      (do let (a, r) ← BitCodec.decode (α := Bytes) bs
          let (b, r) ← BitCodec.decode (α := Bytes) r
          let (c, r) ← BitCodec.decode (α := Bytes) r
          some (⟨a, b, c⟩, r)) := rfl
  rw [hRhs]
  simp only [drKeySchema, decode_pair_step decode_bytes_eq, decode_bytes_eq]
  rcases BitCodec.decode (α := Bytes) bs with _ | ⟨_, r1⟩; · rfl
  dsimp only [Bind.bind, Option.bind]
  rcases BitCodec.decode (α := Bytes) r1 with _ | ⟨_, r2⟩; · rfl
  dsimp only [Bind.bind, Option.bind]
  rcases BitCodec.decode (α := Bytes) r2 with _ | ⟨_, _⟩ <;> rfl

theorem encode_preKeyBundleInput (b : PreKeyBundleInput) :
    encode preKeyBundleInputSchema (preKeyBundleToFVal b) = some (BitCodec.encode b) := by
  have hOpt : encode (.opt (.pair .uint32 .bytes))
      (optToFVal (fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2]) b.opkB?) =
      some (BitCodec.encode b.opkB?) :=
    encode_opt_eq (fun p => encode_pair_eq encode_uint32_eq encode_bytes_eq p) b.opkB?
  have h1 := encode_pair_direct (encode_bytes_eq b.ikB)
    (encode_pair_direct (encode_uint32_eq b.spkId)
      (encode_pair_direct (encode_bytes_eq b.spkB)
        (encode_pair_direct (encode_bytes_eq b.spkSig)
          (encode_pair_direct hOpt
            (encode_pair_direct (encode_uint32_eq b.pqspkId)
              (encode_pair_direct (encode_bytes_eq b.pqspkB) (encode_bytes_eq b.pqspkSig)))))))
  simpa only [preKeyBundleInputSchema, preKeyBundleToFVal, BitCodec.encode,
    SignalPqxdh.NativeCodecs.enc, List.append_assoc] using h1

theorem decode_preKeyBundleInput (bs : List Bool) :
    decode preKeyBundleInputSchema bs =
      (BitCodec.decode (α := PreKeyBundleInput) bs).map fun (b, r) => (preKeyBundleToFVal b, r) := by
  have hU32 : ∀ xs, decode .uint32 xs =
      (BitCodec.decode (α := UInt32) xs).map fun (x, r) => (FVal.nat x.toNat, r) :=
    decode_uint32_eq
  have hPair : ∀ xs, decode (.pair .uint32 .bytes) xs =
      (BitCodec.decode (α := UInt32 × Bytes) xs).map
        fun (p, r) => (FVal.tuple [.nat p.1.toNat, .bytes p.2], r) :=
    fun xs => decode_pair_eq (toA := fun x : UInt32 => .nat x.toNat) (toB := FVal.bytes) hU32 decode_bytes_eq xs
  have hOpt : ∀ xs, decode (.opt (.pair .uint32 .bytes)) xs =
      (BitCodec.decode (α := Option (UInt32 × Bytes)) xs).map
        fun (o, r) => (optToFVal (fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2]) o, r) :=
    fun xs => decode_opt_eq (toF := fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2]) hPair xs
  have hRhs : BitCodec.decode (α := PreKeyBundleInput) bs =
      (do let (ikB, r) ← BitCodec.decode (α := Bytes) bs
          let (spkId, r) ← BitCodec.decode (α := UInt32) r
          let (spkB, r) ← BitCodec.decode (α := Bytes) r
          let (spkSig, r) ← BitCodec.decode (α := Bytes) r
          let (opkB?, r) ← BitCodec.decode (α := Option (UInt32 × Bytes)) r
          let (pqspkId, r) ← BitCodec.decode (α := UInt32) r
          let (pqspkB, r) ← BitCodec.decode (α := Bytes) r
          let (pqspkSig, r) ← BitCodec.decode (α := Bytes) r
          some (⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩, r)) := rfl
  rw [hRhs]
  simp only [preKeyBundleInputSchema, decode_pair_step decode_bytes_eq,
    decode_pair_step (toA := fun x : UInt32 => .nat x.toNat) hU32,
    decode_pair_step (toA := optToFVal (fun p : UInt32 × Bytes => .tuple [.nat p.1.toNat, .bytes p.2])) hOpt,
    decode_bytes_eq]
  rcases BitCodec.decode (α := Bytes) bs with _ | ⟨_, r1⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := UInt32) r1 with _ | ⟨_, r2⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r2 with _ | ⟨_, r3⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r3 with _ | ⟨_, r4⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Option (UInt32 × Bytes)) r4 with _ | ⟨_, r5⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := UInt32) r5 with _ | ⟨_, r6⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r6 with _ | ⟨_, r7⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r7 with _ | ⟨_, _⟩ <;> rfl

theorem encode_handshakeHdr (h : HandshakeHdr) :
    encode handshakeHdrSchema (handshakeHdrToFVal h) = some (BitCodec.encode h) := by
  have hOpt : encode (.opt .uint32) (optToFVal (fun x : UInt32 => .nat x.toNat) h.opkId?) =
      some (BitCodec.encode h.opkId?) :=
    encode_opt_eq encode_uint32_eq h.opkId?
  have h1 := encode_pair_direct (encode_bytes_eq h.ikAPk)
    (encode_pair_direct (encode_bytes_eq h.ekAPk)
      (encode_pair_direct (encode_uint32_eq h.spkId)
        (encode_pair_direct hOpt
          (encode_pair_direct (encode_uint32_eq h.pqspkId) (encode_bytes_eq h.kemCt)))))
  simpa only [handshakeHdrSchema, handshakeHdrToFVal, BitCodec.encode,
    SignalPqxdh.NativeCodecs.enc, List.append_assoc] using h1

theorem decode_handshakeHdr (bs : List Bool) :
    decode handshakeHdrSchema bs =
      (BitCodec.decode (α := HandshakeHdr) bs).map fun (h, r) => (handshakeHdrToFVal h, r) := by
  have hU32 : ∀ xs, decode .uint32 xs =
      (BitCodec.decode (α := UInt32) xs).map fun (x, r) => (FVal.nat x.toNat, r) :=
    decode_uint32_eq
  have hOpt : ∀ xs, decode (.opt .uint32) xs =
      (BitCodec.decode (α := Option UInt32) xs).map
        fun (o, r) => (optToFVal (fun x : UInt32 => .nat x.toNat) o, r) :=
    fun xs => decode_opt_eq (toF := fun x : UInt32 => .nat x.toNat) hU32 xs
  have hRhs : BitCodec.decode (α := HandshakeHdr) bs =
      (do let (ikAPk, r) ← BitCodec.decode (α := Bytes) bs
          let (ekAPk, r) ← BitCodec.decode (α := Bytes) r
          let (spkId, r) ← BitCodec.decode (α := UInt32) r
          let (opkId?, r) ← BitCodec.decode (α := Option UInt32) r
          let (pqspkId, r) ← BitCodec.decode (α := UInt32) r
          let (kemCt, r) ← BitCodec.decode (α := Bytes) r
          some (⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩, r)) := rfl
  rw [hRhs]
  simp only [handshakeHdrSchema, decode_pair_step decode_bytes_eq,
    decode_pair_step (toA := fun x : UInt32 => .nat x.toNat) hU32,
    decode_pair_step (toA := optToFVal (fun x : UInt32 => .nat x.toNat)) hOpt,
    decode_bytes_eq]
  rcases BitCodec.decode (α := Bytes) bs with _ | ⟨_, r1⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r1 with _ | ⟨_, r2⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := UInt32) r2 with _ | ⟨_, r3⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Option UInt32) r3 with _ | ⟨_, r4⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := UInt32) r4 with _ | ⟨_, r5⟩; · rfl
  dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r5 with _ | ⟨_, _⟩ <;> rfl

private theorem encTag (bs : List WireSchema) (t : Nat) {s : WireSchema} {v : FVal} {bv : List Bool}
    (hs : bs[t]? = some s) (hv : encode s v = some bv) :
    encode (.natTagged bs) (.tagged t v) = some (BitCodec.encode t ++ bv) := by
  simpa only [BitCodec.encode, List.append_assoc] using encode_natTagged_eq bs hs hv

private theorem encTag0 (bs : List WireSchema) (t : Nat) (hs : bs[t]? = some .unit) :
    encode (.natTagged bs) (.tagged t .unit) = some (BitCodec.encode t) := by
  have hu : BitCodec.encode () = [] := rfl
  simpa only [hu, List.append_nil] using encTag bs t hs encode_unit_eq

private theorem encTag2 (bs : List WireSchema) (t : Nat) {s1 s2 : WireSchema}
    {v1 v2 : FVal} {b1 b2 : List Bool} (hs : bs[t]? = some (.pair s1 s2))
    (h1 : encode s1 v1 = some b1) (h2 : encode s2 v2 = some b2) :
    encode (.natTagged bs) (.tagged t (.tuple [v1, v2])) = some (BitCodec.encode t ++ b1 ++ b2) := by
  simpa only [List.append_assoc] using encTag bs t hs (encode_pair_direct h1 h2)

private theorem encTag3 (bs : List WireSchema) (t : Nat) {s1 s2 s3 : WireSchema}
    {v1 v2 v3 : FVal} {b1 b2 b3 : List Bool} (hs : bs[t]? = some (.pair s1 (.pair s2 s3)))
    (h1 : encode s1 v1 = some b1) (h2 : encode s2 v2 = some b2) (h3 : encode s3 v3 = some b3) :
    encode (.natTagged bs) (.tagged t (.tuple [v1, .tuple [v2, v3]])) =
      some (BitCodec.encode t ++ b1 ++ b2 ++ b3) := by
  simpa only [List.append_assoc] using encTag bs t hs (encode_pair_direct h1 (encode_pair_direct h2 h3))

private theorem encTag4 (bs : List WireSchema) (t : Nat) {s1 s2 s3 s4 : WireSchema}
    {v1 v2 v3 v4 : FVal} {b1 b2 b3 b4 : List Bool}
    (hs : bs[t]? = some (.pair s1 (.pair s2 (.pair s3 s4))))
    (h1 : encode s1 v1 = some b1) (h2 : encode s2 v2 = some b2)
    (h3 : encode s3 v3 = some b3) (h4 : encode s4 v4 = some b4) :
    encode (.natTagged bs) (.tagged t (.tuple [v1, .tuple [v2, .tuple [v3, v4]]])) =
      some (BitCodec.encode t ++ b1 ++ b2 ++ b3 ++ b4) := by
  simpa only [List.append_assoc] using
    encTag bs t hs (encode_pair_direct h1 (encode_pair_direct h2 (encode_pair_direct h3 h4)))

theorem encode_sessionId {S : Setup} (sid : SessionId S) :
    encode (sessionIdSchema S) (sessionIdToFVal sid) = some (BitCodec.encode sid) := by
  cases sid with
  | sendOPK u i => exact encTag2 (sessionIdBranches S) 0 rfl (encode_fin_eq u) (encode_fin_eq i)
  | sendNoOPK u i => exact encTag2 (sessionIdBranches S) 1 rfl (encode_fin_eq u) (encode_fin_eq i)
  | recvOPK k j o => exact encTag3 (sessionIdBranches S) 2 rfl (encode_fin_eq k) (encode_fin_eq j) (encode_fin_eq o)
  | recvNoOPK k j l => exact encTag3 (sessionIdBranches S) 3 rfl (encode_fin_eq k) (encode_fin_eq j) (encode_fin_eq l)

theorem decode_sessionId (S : Setup) (bs : List Bool) :
    decode (sessionIdSchema S) bs =
      (BitCodec.decode (α := SessionId S) bs).map fun (sid, r) => (sessionIdToFVal sid, r) := by
  have hFin : ∀ n xs, decode (.fin n) xs =
      (BitCodec.decode (α := Fin n) xs).map fun (x, r) => (FVal.nat x.val, r) := decode_fin_eq
  have hRhs : BitCodec.decode (α := SessionId S) bs =
      (do let (t, r) ← BitCodec.decode (α := Nat) bs
          match t with
          | 0 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r
                    let (i, r) ← BitCodec.decode (α := Fin S.N_send_opk) r; some (.sendOPK u i, r)
          | 1 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r
                    let (i, r) ← BitCodec.decode (α := Fin S.N_send_no_opk) r; some (.sendNoOPK u i, r)
          | 2 => do let (k, r) ← BitCodec.decode (α := Fin S.N_id) r
                    let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r
                    let (o, r) ← BitCodec.decode (α := Fin S.N_opk) r; some (.recvOPK k j o, r)
          | 3 => do let (k, r) ← BitCodec.decode (α := Fin S.N_id) r
                    let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r
                    let (l, r) ← BitCodec.decode (α := Fin S.N_no_opk) r; some (.recvNoOPK k j l, r)
          | _ => none) := rfl
  rw [hRhs]; unfold sessionIdSchema; rw [decode_natTagged_eq]
  rcases BitCodec.decode (α := Nat) bs with _ | ⟨t, r⟩; · rfl
  dsimp only [Bind.bind, Option.bind]
  match t with
  | 0 =>
      simp only [sessionIdBranches, List.getElem?_cons_zero,
        decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
      rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_send_opk) r1 with _ | ⟨_, _⟩ <;> rfl
  | 1 =>
      simp only [sessionIdBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
        decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
      rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_send_no_opk) r1 with _ | ⟨_, _⟩ <;> rfl
  | 2 =>
      simp only [sessionIdBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
        decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
      rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, r2⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_opk) r2 with _ | ⟨_, _⟩ <;> rfl
  | 3 =>
      simp only [sessionIdBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
        decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
      rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, r2⟩; · rfl
      dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_no_opk) r2 with _ | ⟨_, _⟩ <;> rfl
  | t + 4 => simp only [sessionIdBranches, List.getElem?_cons_succ, List.getElem?_nil]; rfl

theorem encode_keyIndQuery {S : Setup} (q : KeyIndQuery S) :
    encode (keyIndQuerySchema S) (keyIndQueryToFVal q) = some (BitCodec.encode q) := by
  cases q with
  | initPrin u => exact encTag (keyIndQueryBranches S) 0 rfl (encode_fin_eq u)
  | corruptIK u => exact encTag (keyIndQueryBranches S) 1 rfl (encode_fin_eq u)
  | genSPK u j => exact encTag2 (keyIndQueryBranches S) 2 rfl (encode_fin_eq u) (encode_fin_eq j)
  | genOPK u j o => exact encTag3 (keyIndQueryBranches S) 3 rfl (encode_fin_eq u) (encode_fin_eq j) (encode_fin_eq o)
  | initiateOPK u i b => exact encTag3 (keyIndQueryBranches S) 4 rfl (encode_fin_eq u) (encode_fin_eq i) (encode_preKeyBundleInput b)
  | initiateNoOPK u i b => exact encTag3 (keyIndQueryBranches S) 5 rfl (encode_fin_eq u) (encode_fin_eq i) (encode_preKeyBundleInput b)
  | acceptOPK k j o h => exact encTag4 (keyIndQueryBranches S) 6 rfl (encode_fin_eq k) (encode_fin_eq j) (encode_fin_eq o) (encode_handshakeHdr h)
  | acceptNoOPK k j l h => exact encTag4 (keyIndQueryBranches S) 7 rfl (encode_fin_eq k) (encode_fin_eq j) (encode_fin_eq l) (encode_handshakeHdr h)
  | testSession sid => exact encTag (keyIndQueryBranches S) 8 rfl (encode_sessionId sid)
  | roQuery s => exact encTag (keyIndQueryBranches S) 9 rfl (encode_bytes_eq s)
  | revealDhSecrets => exact encTag0 (keyIndQueryBranches S) 10 rfl
  | revealSessionKey sid => exact encTag (keyIndQueryBranches S) 11 rfl (encode_sessionId sid)
  | registerKey sk => exact encTag (keyIndQueryBranches S) 12 rfl (encode_bytes_eq sk)
  | revealSpkSk u j => exact encTag2 (keyIndQueryBranches S) 13 rfl (encode_fin_eq u) (encode_fin_eq j)

theorem decode_keyIndQuery (S : Setup) (bs : List Bool) :
    decode (keyIndQuerySchema S) bs =
      (BitCodec.decode (α := KeyIndQuery S) bs).map fun (q, r) => (keyIndQueryToFVal q, r) := by
  have hFin : ∀ n xs, decode (.fin n) xs =
      (BitCodec.decode (α := Fin n) xs).map fun (x, r) => (FVal.nat x.val, r) := decode_fin_eq
  have hRhs : BitCodec.decode (α := KeyIndQuery S) bs =
      (do let (t, r) ← BitCodec.decode (α := Nat) bs
          match t with
          | 0 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; some (.initPrin u, r)
          | 1 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; some (.corruptIK u, r)
          | 2 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r; some (.genSPK u j, r)
          | 3 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r; let (o, r) ← BitCodec.decode (α := Fin S.N_opk) r; some (.genOPK u j o, r)
          | 4 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; let (i, r) ← BitCodec.decode (α := Fin S.N_send_opk) r; let (b, r) ← BitCodec.decode (α := PreKeyBundleInput) r; some (.initiateOPK u i b, r)
          | 5 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; let (i, r) ← BitCodec.decode (α := Fin S.N_send_no_opk) r; let (b, r) ← BitCodec.decode (α := PreKeyBundleInput) r; some (.initiateNoOPK u i b, r)
          | 6 => do let (k, r) ← BitCodec.decode (α := Fin S.N_id) r; let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r; let (o, r) ← BitCodec.decode (α := Fin S.N_opk) r; let (h, r) ← BitCodec.decode (α := HandshakeHdr) r; some (.acceptOPK k j o h, r)
          | 7 => do let (k, r) ← BitCodec.decode (α := Fin S.N_id) r; let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r; let (l, r) ← BitCodec.decode (α := Fin S.N_no_opk) r; let (h, r) ← BitCodec.decode (α := HandshakeHdr) r; some (.acceptNoOPK k j l h, r)
          | 8 => do let (sid, r) ← BitCodec.decode (α := SessionId S) r; some (.testSession sid, r)
          | 9 => do let (s, r) ← BitCodec.decode (α := Bytes) r; some (.roQuery s, r)
          | 10 => some (.revealDhSecrets, r)
          | 11 => do let (sid, r) ← BitCodec.decode (α := SessionId S) r; some (.revealSessionKey sid, r)
          | 12 => do let (sk, r) ← BitCodec.decode (α := Bytes) r; some (.registerKey sk, r)
          | 13 => do let (u, r) ← BitCodec.decode (α := Fin S.N_id) r; let (j, r) ← BitCodec.decode (α := Fin S.N_recv) r; some (.revealSpkSk u j, r)
          | _ => none) := rfl
  rw [hRhs]; unfold keyIndQuerySchema; rw [decode_natTagged_eq]
  rcases BitCodec.decode (α := Nat) bs with _ | ⟨t, r⟩; · rfl
  dsimp only [Bind.bind, Option.bind]
  match t with
  | 0 => simp only [keyIndQueryBranches, List.getElem?_cons_zero, hFin]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, _⟩ <;> rfl
  | 1 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, hFin]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, _⟩ <;> rfl
  | 2 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, _⟩ <;> rfl
  | 3 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_opk) r2 with _ | ⟨_, _⟩ <;> rfl
  | 4 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), decode_preKeyBundleInput]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_send_opk) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := PreKeyBundleInput) r2 with _ | ⟨_, _⟩ <;> rfl
  | 5 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), decode_preKeyBundleInput]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_send_no_opk) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := PreKeyBundleInput) r2 with _ | ⟨_, _⟩ <;> rfl
  | 6 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), decode_handshakeHdr]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_opk) r2 with _ | ⟨_, r3⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := HandshakeHdr) r3 with _ | ⟨_, _⟩ <;> rfl
  | 7 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), decode_handshakeHdr]
         rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_no_opk) r2 with _ | ⟨_, r3⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := HandshakeHdr) r3 with _ | ⟨_, _⟩ <;> rfl
  | 8 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_sessionId]
         rcases BitCodec.decode (α := SessionId S) r with _ | ⟨_, _⟩ <;> rfl
  | 9 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_bytes_eq]
         rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, _⟩ <;> rfl
  | 10 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_unit_eq]; rfl
  | 11 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_sessionId]
          rcases BitCodec.decode (α := SessionId S) r with _ | ⟨_, _⟩ <;> rfl
  | 12 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_bytes_eq]
          rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, _⟩ <;> rfl
  | 13 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
            decode_pair_step (toA := fun x : Fin _ => .nat x.val) (hFin _), hFin]
          rcases BitCodec.decode (α := Fin S.N_id) r with _ | ⟨_, r1⟩; · rfl
          dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Fin S.N_recv) r1 with _ | ⟨_, _⟩ <;> rfl
  | t + 14 => simp only [keyIndQueryBranches, List.getElem?_cons_succ, List.getElem?_nil]; rfl

theorem encode_keyIndResp (resp : KeyIndResponse) :
    encode keyIndRespSchema (keyIndRespToFVal resp) = some (BitCodec.encode resp) := by
  cases resp with
  | noneResp => exact encTag0 keyIndRespBranches 0 rfl
  | initPrinResp a b => exact encTag2 keyIndRespBranches 1 rfl (encode_bytes_eq a) (encode_bytes_eq b)
  | pkResp pk => exact encTag keyIndRespBranches 2 rfl (encode_bytes_eq pk)
  | corrResp a b => exact encTag2 keyIndRespBranches 3 rfl (encode_bytes_eq a) (encode_bytes_eq b)
  | bundleResp b => exact encTag keyIndRespBranches 4 rfl (encode_preKeyBundleInput b)
  | hdrResp h => exact encTag keyIndRespBranches 5 rfl (encode_handshakeHdr h)
  | initUnfreshResp k h => exact encTag2 keyIndRespBranches 6 rfl (encode_drKey k) (encode_handshakeHdr h)
  | acceptFreshResp => exact encTag0 keyIndRespBranches 7 rfl
  | drKeyResp k => exact encTag keyIndRespBranches 8 rfl (encode_drKey k)
  | dhSecretsResp a b c d =>
      have hL := fun xs => encode_list_eq encode_bytes_eq xs
      exact encTag4 keyIndRespBranches 9 rfl (hL a) (hL b) (hL c) (hL d)
  | spkSkResp sk => exact encTag keyIndRespBranches 10 rfl (encode_bytes_eq sk)

theorem decode_keyIndResp (bs : List Bool) :
    decode keyIndRespSchema bs =
      (BitCodec.decode (α := KeyIndResponse) bs).map fun (resp, r) => (keyIndRespToFVal resp, r) := by
  have hList : ∀ xs, decode (.list .bytes) xs =
      (BitCodec.decode (α := List Bytes) xs).map fun (ls, r) => (FVal.list (ls.map FVal.bytes), r) :=
    fun xs => decode_list_eq (toF := FVal.bytes) decode_bytes_eq xs
  have hRhs : BitCodec.decode (α := KeyIndResponse) bs =
      (do let (t, r) ← BitCodec.decode (α := Nat) bs
          match t with
          | 0 => some (.noneResp, r)
          | 1 => do let (a, r) ← BitCodec.decode (α := Bytes) r; let (b, r) ← BitCodec.decode (α := Bytes) r; some (.initPrinResp a b, r)
          | 2 => do let (pk, r) ← BitCodec.decode (α := Bytes) r; some (.pkResp pk, r)
          | 3 => do let (a, r) ← BitCodec.decode (α := Bytes) r; let (b, r) ← BitCodec.decode (α := Bytes) r; some (.corrResp a b, r)
          | 4 => do let (b, r) ← BitCodec.decode (α := PreKeyBundleInput) r; some (.bundleResp b, r)
          | 5 => do let (h, r) ← BitCodec.decode (α := HandshakeHdr) r; some (.hdrResp h, r)
          | 6 => do let (k, r) ← BitCodec.decode (α := DRKey) r; let (h, r) ← BitCodec.decode (α := HandshakeHdr) r; some (.initUnfreshResp k h, r)
          | 7 => some (.acceptFreshResp, r)
          | 8 => do let (k, r) ← BitCodec.decode (α := DRKey) r; some (.drKeyResp k, r)
          | 9 => do let (a, r) ← BitCodec.decode (α := List Bytes) r; let (b, r) ← BitCodec.decode (α := List Bytes) r; let (c, r) ← BitCodec.decode (α := List Bytes) r; let (d, r) ← BitCodec.decode (α := List Bytes) r; some (.dhSecretsResp a b c d, r)
          | 10 => do let (sk, r) ← BitCodec.decode (α := Bytes) r; some (.spkSkResp sk, r)
          | _ => none) := rfl
  rw [hRhs]; unfold keyIndRespSchema; rw [decode_natTagged_eq]
  rcases BitCodec.decode (α := Nat) bs with _ | ⟨t, r⟩; · rfl
  dsimp only [Bind.bind, Option.bind]
  match t with
  | 0 => simp only [keyIndRespBranches, List.getElem?_cons_zero, decode_unit_eq]; rfl
  | 1 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step decode_bytes_eq, decode_bytes_eq]
         rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r1 with _ | ⟨_, _⟩ <;> rfl
  | 2 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_bytes_eq]
         rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, _⟩ <;> rfl
  | 3 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step decode_bytes_eq, decode_bytes_eq]
         rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := Bytes) r1 with _ | ⟨_, _⟩ <;> rfl
  | 4 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_preKeyBundleInput]
         rcases BitCodec.decode (α := PreKeyBundleInput) r with _ | ⟨_, _⟩ <;> rfl
  | 5 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_handshakeHdr]
         rcases BitCodec.decode (α := HandshakeHdr) r with _ | ⟨_, _⟩ <;> rfl
  | 6 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step decode_drKey, decode_handshakeHdr]
         rcases BitCodec.decode (α := DRKey) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := HandshakeHdr) r1 with _ | ⟨_, _⟩ <;> rfl
  | 7 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_unit_eq]; rfl
  | 8 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_drKey]
         rcases BitCodec.decode (α := DRKey) r with _ | ⟨_, _⟩ <;> rfl
  | 9 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero,
           decode_pair_step (toA := fun ls : List Bytes => FVal.list (ls.map FVal.bytes)) hList, hList]
         rcases BitCodec.decode (α := List Bytes) r with _ | ⟨_, r1⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := List Bytes) r1 with _ | ⟨_, r2⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := List Bytes) r2 with _ | ⟨_, r3⟩; · rfl
         dsimp only [Bind.bind, Option.bind]; rcases BitCodec.decode (α := List Bytes) r3 with _ | ⟨_, _⟩ <;> rfl
  | 10 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_cons_zero, decode_bytes_eq]
          rcases BitCodec.decode (α := Bytes) r with _ | ⟨_, _⟩ <;> rfl
  | t + 11 => simp only [keyIndRespBranches, List.getElem?_cons_succ, List.getElem?_nil]; rfl

theorem encode_shcrIn1 (p : Bytes × Bytes) :
    encode shcrIn1Schema (bytesPairToFVal p) = some (BitCodec.encode p) :=
  encode_pair_eq encode_bytes_eq encode_bytes_eq p
theorem decode_shcrIn1 (bs : List Bool) :
    decode shcrIn1Schema bs = (BitCodec.decode (α := Bytes × Bytes) bs).map fun (p, r) => (bytesPairToFVal p, r) :=
  decode_pair_eq decode_bytes_eq decode_bytes_eq bs
theorem encode_shcrCh (pk : Bytes) : encode shcrChSchema (.bytes pk) = some (BitCodec.encode pk) :=
  encode_bytes_eq pk
theorem decode_shcrCh (bs : List Bool) :
    decode shcrChSchema bs = (BitCodec.decode (α := Bytes) bs).map fun (pk, r) => (.bytes pk, r) :=
  decode_bytes_eq bs
theorem encode_shcrIn2 (p : Bytes × Bytes) :
    encode shcrIn2Schema (bytesPairToFVal p) = some (BitCodec.encode p) :=
  encode_pair_eq encode_bytes_eq encode_bytes_eq p
theorem decode_shcrIn2 (bs : List Bool) :
    decode shcrIn2Schema bs = (BitCodec.decode (α := Bytes × Bytes) bs).map fun (p, r) => (bytesPairToFVal p, r) :=
  decode_pair_eq decode_bytes_eq decode_bytes_eq bs
theorem encode_shcrOut (ct : Bytes) : encode shcrOutSchema (.bytes ct) = some (BitCodec.encode ct) :=
  encode_bytes_eq ct
theorem decode_shcrOut (bs : List Bool) :
    decode shcrOutSchema bs = (BitCodec.decode (α := Bytes) bs).map fun (ct, r) => (.bytes ct, r) :=
  decode_bytes_eq bs

private theorem fits_of_le_pow32 {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 2 ^ 32) : Fits w n :=
  Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (by decide : 2 ^ 32 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) hw))

theorem keyIndQuerySchema_fitsW {S : Setup} {w : Nat} (hw : 64 ≤ w) (hS : SetupFits32 S) :
    (keyIndQuerySchema S).fitsW w := by
  have f14 : Fits w 14 := fits_of_le_pow32 hw (by decide)
  have f4 : Fits w 4 := fits_of_le_pow32 hw (by decide)
  have fId := fits_of_le_pow32 hw hS.1; have fRecv := fits_of_le_pow32 hw hS.2.1
  have fOpk := fits_of_le_pow32 hw hS.2.2.1; have fNoOpk := fits_of_le_pow32 hw hS.2.2.2.1
  have fSOpk := fits_of_le_pow32 hw hS.2.2.2.2.1; have fSNoOpk := fits_of_le_pow32 hw hS.2.2.2.2.2
  simp only [keyIndQuerySchema, keyIndQueryBranches, sessionIdSchema, sessionIdBranches,
    preKeyBundleInputSchema, handshakeHdrSchema, WireSchema.fitsW, WireSchema.fitsWList,
    List.length_cons, List.length_nil]
  refine ⟨f14, fId, fId, ⟨fId, fRecv⟩, ⟨fId, fRecv, fOpk⟩, ⟨fId, fSOpk, by simp⟩,
    ⟨fId, fSNoOpk, by simp⟩, ⟨fId, fRecv, fOpk, by simp⟩, ⟨fId, fRecv, fNoOpk, by simp⟩,
    ⟨f4, ⟨fId, fSOpk⟩, ⟨fId, fSNoOpk⟩, ⟨fId, fRecv, fOpk⟩, ⟨fId, fRecv, fNoOpk⟩, trivial⟩,
    trivial, trivial,
    ⟨f4, ⟨fId, fSOpk⟩, ⟨fId, fSNoOpk⟩, ⟨fId, fRecv, fOpk⟩, ⟨fId, fRecv, fNoOpk⟩, trivial⟩,
    trivial, ⟨fId, fRecv⟩, trivial⟩

theorem keyIndRespSchema_fitsW {w : Nat} (hw : 64 ≤ w) : keyIndRespSchema.fitsW w := by
  simpa [keyIndRespSchema, keyIndRespBranches, preKeyBundleInputSchema, handshakeHdrSchema,
    drKeySchema, WireSchema.fitsW, WireSchema.fitsWList] using fits_of_le_pow32 hw (by decide : 11 ≤ 2 ^ 32)

theorem shcrIn1Schema_fitsW (w : Nat) : shcrIn1Schema.fitsW w := ⟨trivial, trivial⟩
theorem shcrChSchema_fitsW (w : Nat) : shcrChSchema.fitsW w := trivial
theorem shcrIn2Schema_fitsW (w : Nat) : shcrIn2Schema.fitsW w := ⟨trivial, trivial⟩
theorem shcrOutSchema_fitsW (w : Nat) : shcrOutSchema.fitsW w := trivial

/-! ## 2. Function IDs & Effective Clamped Parameters -/

@[expose] def avlBaseId : Nat := 0
@[expose] def cryptoBaseId : Nat := 5
@[expose] def idRevList : Nat := 33
@[expose] def idSidEq : Nat := 34
@[expose] def idFindPrinById : Nat := 35
@[expose] def idFindSpkByKey : Nat := 36
@[expose] def idFindOpkByKey : Nat := 37
@[expose] def idHasTriple : Nat := 38
@[expose] def idHasSeenKyber : Nat := 39
@[expose] def idHasBytes : Nat := 40
@[expose] def idFindHonestPrin : Nat := 41
@[expose] def idIsGameSpk : Nat := 42
@[expose] def idIsGameOpk : Nat := 43
@[expose] def idIsAdvReg : Nat := 44
@[expose] def idKoskBundleOk : Nat := 45
@[expose] def idSessionPartner : Nat := 46
@[expose] def idFindPartner : Nat := 47
@[expose] def idFindSessBySid : Nat := 48
@[expose] def idMapCorruptPrin : Nat := 49
@[expose] def idMapConsumeOpk : Nat := 50
@[expose] def idMapMarkSess : Nat := 51
@[expose] def idEvalRo : Nat := 52
@[expose] def idExtractColliding : Nat := 53
@[expose] def idFinishInitiate : Nat := 54
@[expose] def idHandleInitPrin : Nat := 55
@[expose] def idHandleCorruptIK : Nat := 56
@[expose] def idHandleGenSPK : Nat := 57
@[expose] def idHandleGenOPK : Nat := 58
@[expose] def idHandleInitiate : Nat := 59
@[expose] def idAcceptFinish : Nat := 60
@[expose] def idHandleAccept : Nat := 61
@[expose] def idHandleTestSess : Nat := 62
@[expose] def idHandleRevealSess : Nat := 63
@[expose] def idHandleRegisterKey : Nat := 64
@[expose] def idHandleRevealSpkSk : Nat := 65
@[expose] def idDispatch : Nat := 66
@[expose] def idShcrInit : Nat := 67
@[expose] def idShcrHandle1 : Nat := 68
@[expose] def idShcrOnHalt1 : Nat := 69
@[expose] def idShcrResume : Nat := 70
@[expose] def idShcrHandle2 : Nat := 71
@[expose] def idShcrFinish : Nat := 72
@[expose] def shcrFProgCount : Nat := 73

/-- Effective target-bundle flag: `true` iff `tb? = some t` with `t ≤ b.q_total`. -/
@[expose] def effHasTb (tb? : Option Nat) (b : QueryBudget) : Bool :=
  match tb? with | none => false | some t => decide (t ≤ b.q_total)
/-- Effective target-bundle ordinal clamped to `≤ b.q_total` (`0` when disabled). -/
@[expose] def effTbVal (tb? : Option Nat) (b : QueryBudget) : Nat :=
  match tb? with | none => 0 | some t => if t ≤ b.q_total then t else 0
/-- Effective pause send-index clamped to `≤ b.q_total + 1`. -/
@[expose] def effSIdx (sIdx : Nat) (b : QueryBudget) : Nat := min sIdx (b.q_total + 1)

theorem effTbVal_le (tb? : Option Nat) (b : QueryBudget) : effTbVal tb? b ≤ b.q_total := by
  cases tb? with
  | none => exact Nat.zero_le _
  | some t => dsimp only [effTbVal]; split_ifs with h; exact h; exact Nat.zero_le _
theorem effSIdx_le (sIdx : Nat) (b : QueryBudget) : effSIdx sIdx b ≤ b.q_total + 1 := Nat.min_le_right _ _

/-! ## 3. Helper `FunVM` Functions (`33..66`) -/

@[expose] def revListFn : FFunc := ⟨1, 5, seqList [
  .mov 1 0, .mkNil 2, .isNil 3 1, .boolNot 3 3,
  .whileTrue 3 (seqList [.head 4 1, .tail 1 1, .mkCons 2 4 2, .isNil 3 1, .boolNot 3 3]),
  .mov 0 2 ]⟩

@[expose] def sidEqFn : FFunc := ⟨2, 10, seqList [
  .getTag 2 0, .getTag 3 1, .natOp 4 .eq 2 3,
  .ifTrue 4 (seqList [
    .getPay 5 0, .getPay 6 1, .getField 7 5 0, .getField 8 6 0, .natOp 4 .eq 7 8,
    .ifTrue 4 (seqList [
      .constNat 9 2, .natOp 4 .lt 2 9,
      .ifTrue 4 (seqList [.getField 7 5 1, .getField 8 6 1, .natOp 0 .eq 7 8])
        (seqList [
          .getField 5 5 1, .getField 6 6 1, .getField 7 5 0, .getField 8 6 0, .natOp 4 .eq 7 8,
          .ifTrue 4 (seqList [.getField 7 5 1, .getField 8 6 1, .natOp 0 .eq 7 8]) (.constBool 0 false) ])
    ]) (.constBool 0 false)
  ]) (.constBool 0 false) ]⟩

@[expose] def findPrinByIdFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 7, .mkTag 0 0 7, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 0, .natOp 6 .eq 5 1,
    .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def findSpkByKeyFn : FFunc := ⟨3, 9, seqList [
  .mov 3 0, .constUnit 8, .mkTag 0 0 8, .isNil 4 3, .boolNot 4 4,
  .whileTrue 4 (seqList [
    .head 5 3, .tail 3 3, .getField 6 5 0, .natOp 7 .eq 6 1,
    .ifTrue 7 (seqList [.getField 6 5 1, .natOp 7 .eq 6 2,
      .ifTrue 7 (seqList [.mkTag 0 1 5, .constBool 4 false]) (seqList [.isNil 4 3, .boolNot 4 4]) ])
      (seqList [.isNil 4 3, .boolNot 4 4]) ]) ]⟩

@[expose] def findOpkByKeyFn : FFunc := ⟨4, 10, seqList [
  .mov 4 0, .constUnit 9, .mkTag 0 0 9, .isNil 5 4, .boolNot 5 5,
  .whileTrue 5 (seqList [
    .head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
    .ifTrue 8 (seqList [.getField 7 6 1, .natOp 8 .eq 7 2,
      .ifTrue 8 (seqList [.getField 7 6 2, .natOp 8 .eq 7 3,
        .ifTrue 8 (seqList [.mkTag 0 1 6, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5]) ])
        (seqList [.isNil 5 4, .boolNot 5 5]) ])
      (seqList [.isNil 5 4, .boolNot 5 5]) ]) ]⟩

@[expose] def hasTripleFn : FFunc := ⟨4, 9, seqList [
  .mov 4 0, .constBool 0 false, .isNil 5 4, .boolNot 5 5,
  .whileTrue 5 (seqList [
    .head 6 4, .tail 4 4, .getField 7 6 0, .natOp 8 .eq 7 1,
    .ifTrue 8 (seqList [.getField 7 6 1, .natOp 8 .eq 7 2,
      .ifTrue 8 (seqList [.getField 7 6 2, .natOp 8 .eq 7 3,
        .ifTrue 8 (seqList [.constBool 0 true, .constBool 5 false]) (seqList [.isNil 5 4, .boolNot 5 5]) ])
        (seqList [.isNil 5 4, .boolNot 5 5]) ])
      (seqList [.isNil 5 4, .boolNot 5 5]) ]) ]⟩

@[expose] def hasSeenKyberFn : FFunc := ⟨5, 10, seqList [
  .mov 5 0, .constBool 0 false, .isNil 6 5, .boolNot 6 6,
  .whileTrue 6 (seqList [
    .head 7 5, .tail 5 5, .getField 8 7 0, .natOp 9 .eq 8 1,
    .ifTrue 9 (seqList [.getField 8 7 1, .natOp 9 .eq 8 2,
      .ifTrue 9 (seqList [.getField 8 7 2, .natOp 9 .eq 8 3,
        .ifTrue 9 (seqList [.getField 8 7 3, .bytesEq 9 8 4,
          .ifTrue 9 (seqList [.constBool 0 true, .constBool 6 false]) (seqList [.isNil 6 5, .boolNot 6 6]) ])
          (seqList [.isNil 6 5, .boolNot 6 6]) ])
        (seqList [.isNil 6 5, .boolNot 6 6]) ])
      (seqList [.isNil 6 5, .boolNot 6 6]) ]) ]⟩

@[expose] def hasBytesFn : FFunc := ⟨2, 7, seqList [
  .mov 2 0, .constBool 0 false, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .bytesEq 5 4 1,
    .ifTrue 5 (seqList [.constBool 0 true, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def findHonestPrinFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 7, .mkTag 0 0 7, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 2, .call 6 (cryptoBaseId + idPow8Eq) [1, 5],
    .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def isGameSpkFn : FFunc := ⟨2, 7, seqList [
  .mov 2 0, .constBool 0 false, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 3, .call 6 (cryptoBaseId + idPow8Eq) [5, 1],
    .ifTrue 6 (seqList [.constBool 0 true, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def isGameOpkFn : FFunc := ⟨2, 7, seqList [
  .mov 2 0, .constBool 0 false, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 4, .call 6 (cryptoBaseId + idPow8Eq) [5, 1],
    .ifTrue 6 (seqList [.constBool 0 true, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def isAdvRegFn : FFunc := ⟨2, 4, seqList [
  .call 2 (cryptoBaseId + idPrimPow8) [1], .call 0 idHasBytes [0, 2] ]⟩

@[expose] def koskBundleOkFn : FFunc := ⟨5, 13, seqList [
  .getField 5 4 0, .getField 6 4 1, .getField 6 6 1, .getField 7 6 0,
  .getField 6 6 1, .getField 6 6 1, .getField 8 6 0,
  .call 9 idFindHonestPrin [0, 5], .getTag 10 9, .constNat 11 1, .natOp 12 .eq 10 11,
  .ifTrue 12 (.constBool 9 true) (.call 9 idIsAdvReg [3, 5]),
  .ifTrue 9 (seqList [
    .call 9 idIsGameSpk [1, 7],
    .ifTrue 9 (.constBool 9 true) (.call 9 idIsAdvReg [3, 7]),
    .ifTrue 9 (seqList [
      .getTag 10 8, .constNat 11 0, .natOp 12 .eq 10 11,
      .ifTrue 12 (.constBool 0 true) (seqList [
        .getPay 10 8, .getField 10 10 1, .call 9 idIsGameOpk [2, 10],
        .ifTrue 9 (.constBool 0 true) (.call 0 idIsAdvReg [3, 10]) ])
    ]) (.constBool 0 false)
  ]) (.constBool 0 false) ]⟩

@[expose] def sessionPartnerFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 6, .getField 3 1 6, .bytesEq 4 2 3,
  .ifTrue 4 (seqList [.getField 2 0 4, .getField 3 1 4, .bytesEq 4 2 3,
    .ifTrue 4 (seqList [.getField 2 0 7, .getField 3 1 7, .bytesEq 4 2 3,
      .ifTrue 4 (seqList [.getField 5 0 3, .getField 6 1 3, .getTag 7 5, .getTag 8 6, .natOp 4 .eq 7 8,
        .ifTrue 4 (seqList [.getField 2 0 5, .getField 3 1 5, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
          .ifTrue 4 (seqList [.getField 2 0 1, .getField 3 1 1, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
            .ifTrue 4 (seqList [.getField 2 0 2, .getField 3 1 2, .call 4 (cryptoBaseId + idPow8Eq) [2, 3],
              .ifTrue 4 (seqList [.constNat 9 1, .natOp 4 .eq 7 9,
                .ifTrue 4 (seqList [.getPay 2 5, .getPay 3 6, .call 0 (cryptoBaseId + idPow8Eq) [2, 3]])
                  (.constBool 0 true)]) (.constBool 0 false)]) (.constBool 0 false)]) (.constBool 0 false)])
          (.constBool 0 false)]) (.constBool 0 false)]) (.constBool 0 false)]) (.constBool 0 false) ]⟩

@[expose] def findPartnerFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 7, .mkTag 0 0 7, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .call 5 idSessionPartner [4, 1],
    .ifTrue 5 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def findSessBySidFn : FFunc := ⟨2, 8, seqList [
  .mov 2 0, .constUnit 7, .mkTag 0 0 7, .isNil 3 2, .boolNot 3 3,
  .whileTrue 3 (seqList [
    .head 4 2, .tail 2 2, .getField 5 4 0, .call 6 idSidEq [5, 1],
    .ifTrue 6 (seqList [.mkTag 0 1 4, .constBool 3 false]) (seqList [.isNil 3 2, .boolNot 3 3]) ]) ]⟩

@[expose] def mapCorruptPrinFn : FFunc := ⟨2, 9, seqList [
  .mov 2 0, .mkNil 3, .isNil 4 2, .boolNot 4 4,
  .whileTrue 4 (seqList [
    .head 5 2, .tail 2 2, .getField 6 5 0, .natOp 7 .eq 6 1,
    .ifTrue 7 (seqList [.constBool 8 true, .setField 5 5 3 8]) .skip,
    .mkCons 3 5 3, .isNil 4 2, .boolNot 4 4 ]),
  .call 0 idRevList [3] ]⟩

@[expose] def mapConsumeOpkFn : FFunc := ⟨4, 10, seqList [
  .mov 4 0, .mkNil 5, .isNil 6 4, .boolNot 6 6,
  .whileTrue 6 (seqList [
    .head 7 4, .tail 4 4, .getField 8 7 0, .natOp 9 .eq 8 1,
    .ifTrue 9 (seqList [.getField 8 7 1, .natOp 9 .eq 8 2,
      .ifTrue 9 (seqList [.getField 8 7 2, .natOp 9 .eq 8 3,
        .ifTrue 9 (seqList [.constBool 8 true, .setField 7 7 5 8]) .skip]) .skip]) .skip,
    .mkCons 5 7 5, .isNil 6 4, .boolNot 6 6 ]),
  .call 0 idRevList [5] ]⟩

@[expose] def mapMarkSessFn : FFunc := ⟨3, 10, seqList [
  .mov 3 0, .mkNil 4, .isNil 5 3, .boolNot 5 5,
  .whileTrue 5 (seqList [
    .head 6 3, .tail 3 3, .getField 7 6 0, .call 8 idSidEq [7, 1],
    .ifTrue 8 (seqList [.constBool 9 true, .ifTrue 2 (.setField 6 6 11 9) (.setField 6 6 12 9)]) .skip,
    .mkCons 4 6 4, .isNil 5 3, .boolNot 5 5 ]),
  .call 0 idRevList [4] ]⟩

@[expose] def evalRoFn : FFunc := ⟨2, 8, seqList [
  .call 2 (avlGetId avlBaseId) [0, 1], .getTag 3 2, .constNat 4 1, .natOp 5 .eq 3 4,
  .ifTrue 5 (seqList [.getPay 6 2, .mkTuple 0 [6, 0]])
    (seqList [.call 6 (cryptoBaseId + idSampleDRKey96) [],
      .call 7 (avlInsertId avlBaseId) [0, 1, 6], .mkTuple 0 [6, 7]]) ]⟩

@[expose] def extractCollidingFn (qMax : Nat) : FFunc := ⟨6, 15, seqList [
  .mov 6 5, .constNat 7 qMax, .constNat 8 0, .constNat 9 1,
  .bytesEq 14 2 0, .boolNot 14 14, .mov 0 4,
  .isNil 10 6, .boolNot 10 10, .ifTrue 10 (.natOp 10 .lt 8 7) (.constBool 10 false),
  .whileTrue 10 (seqList [
    .head 11 6, .tail 6 6, .natOp 7 .sub 7 9,
    .call 12 (cryptoBaseId + idPrimKemDecaps) [1, 11],
    .getTag 13 12, .natOp 13 .eq 13 9,
    .ifTrue 13 (seqList [.getPay 12 12, .bytesEq 13 12 3,
      .ifTrue 13 (seqList [
        .ifTrue 14 (.constBool 13 true) (seqList [.bytesEq 13 11 4, .boolNot 13 13]),
        .ifTrue 13 (seqList [.mov 0 11, .constBool 10 false])
          (seqList [.isNil 10 6, .boolNot 10 10, .ifTrue 10 (.natOp 10 .lt 8 7) (.constBool 10 false)])])
        (seqList [.isNil 10 6, .boolNot 10 10, .ifTrue 10 (.natOp 10 .lt 8 7) (.constBool 10 false)])])
      (seqList [.isNil 10 6, .boolNot 10 10, .ifTrue 10 (.natOp 10 .lt 8 7) (.constBool 10 false)]) ]) ]⟩

@[expose] def finishInitiateFn : FFunc := ⟨7, 29, seqList [
  .getField 7 2 0, .getField 21 2 1, .getField 8 21 0, .getField 21 21 1,
  .getField 9 21 0, .getField 21 21 1, .getField 21 21 1, .getField 10 21 0,
  .getField 21 21 1, .getField 11 21 0, .getField 21 21 1, .getField 12 21 0,
  .getField 13 3 1, .getField 14 3 2,
  .call 15 (cryptoBaseId + idPrimX25519Base) [4],
  .call 16 (cryptoBaseId + idPrimX25519) [13, 9],
  .call 17 (cryptoBaseId + idPrimX25519) [4, 7],
  .call 18 (cryptoBaseId + idPrimX25519) [4, 9],
  .getTag 21 10, .constNat 22 0, .natOp 23 .eq 21 22,
  .ifTrue 23 (seqList [.constUnit 21, .mkTag 19 0 21, .mkTag 20 0 21, .mkTag 22 0 21])
    (seqList [.getPay 21 10, .getField 24 21 0, .getField 25 21 1,
      .mkTag 20 1 24, .mkTag 19 1 25,
      .call 26 (cryptoBaseId + idPrimX25519) [4, 25], .mkTag 22 1 26]),
  .call 23 (cryptoBaseId + idBuildSecrets) [16, 17, 18, 22, 5],
  .getField 24 0 9, .call 24 idEvalRo [24, 23],
  .getField 23 24 0, .getField 24 24 1,
  .getField 25 0 1, .call 25 idFindHonestPrin [25, 7],
  .getTag 26 25, .constNat 27 1, .natOp 21 .eq 26 27,
  .ifTrue 21 (seqList [.getPay 25 25, .getField 26 25 3, .boolNot 26 26]) (.constBool 26 false),
  .constBool 27 false,
  .mkTuple 25 [1, 7, 9, 19, 12, 14, 15, 6, 26, 23, 23, 27, 27],
  .getField 28 0 5, .call 28 idFindPartner [28, 25],
  .getTag 26 28, .constNat 27 1, .natOp 26 .eq 26 27,
  .ifTrue 26 (seqList [.getPay 28 28, .getField 28 28 10]) (.call 28 (cryptoBaseId + idSampleDRKey96) []),
  .setField 25 25 10 28,
  .getField 26 0 4, .mkCons 26 25 26, .setField 0 0 4 26, .setField 0 0 9 24,
  .getField 26 0 12, .constNat 27 1, .natOp 26 .add 26 27, .setField 0 0 12 26,
  .mkTuple 26 [11, 6], .mkTuple 26 [20, 26], .mkTuple 26 [8, 26], .mkTuple 26 [15, 26], .mkTuple 26 [14, 26],
  .ifTrue 21 (.mkTag 27 5 26) (seqList [.mkTuple 27 [23, 26], .mkTag 27 6 27]),
  .mkTuple 0 [0, 27] ]⟩

@[expose] def mkRespNone (stV dstV tmp1 tmp2 : FVar) : FStmt :=
  seqList [.constUnit tmp1, .mkTag tmp2 0 tmp1, .mkTuple dstV [stV, tmp2]]

@[expose] def mkContNone (stV dstV tmp1 tmp2 : FVar) : FStmt :=
  seqList [.constUnit tmp1, .mkTag tmp2 0 tmp1, .mkTuple tmp1 [stV, tmp2], .mkTag dstV 0 tmp1]

@[expose] def handleInitPrinFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 1, .call 3 idFindPrinById [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (mkRespNone 0 0 7 8)
    (seqList [.randBytes 3 32, .call 4 (cryptoBaseId + idPrimX25519Base) [3],
      .constBool 5 false, .mkTuple 6 [1, 3, 4, 5], .mkCons 2 6 2, .setField 0 0 1 2,
      .mkTuple 7 [4, 4], .mkTag 8 1 7, .mkTuple 0 [0, 8]]) ]⟩

@[expose] def handleCorruptIKFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 1, .call 3 idFindPrinById [2, 1], .getTag 4 3, .constNat 5 0, .natOp 6 .eq 4 5,
  .ifTrue 6 (mkRespNone 0 0 7 8)
    (seqList [.getPay 3 3, .getField 7 3 1, .call 2 idMapCorruptPrin [2, 1], .setField 0 0 1 2,
      .mkTuple 8 [7, 7], .mkTag 8 3 8, .mkTuple 0 [0, 8]]) ]⟩

@[expose] def handleGenSPKFn (hasTb : Bool) (tbVal : Nat) : FFunc := ⟨3, 24, seqList [
  .getField 3 0 2, .call 4 idFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (mkRespNone 0 0 8 9)
    (seqList [
      .getField 4 0 1, .call 5 idFindPrinById [4, 1], .getTag 6 5, .constNat 7 0, .natOp 8 .eq 6 7,
      .ifTrue 8 (mkRespNone 0 0 8 9)
        (seqList [
          .getPay 5 5, .getField 6 5 1, .getField 7 5 2,
          .randBytes 8 32, .call 9 (cryptoBaseId + idPrimX25519Base) [8],
          .randBytes 10 64, .call 11 (cryptoBaseId + idEncodeEC) [9],
          .call 12 (cryptoBaseId + idPrimSigSign) [6, 11, 10],
          .constBool 13 hasTb,
          .ifTrue 13 (seqList [.getField 14 0 11, .constNat 15 tbVal, .natOp 13 .eq 14 15]) .skip,
          .ifTrue 13 (seqList [.getField 14 0 14, .getField 15 14 0, .getField 16 14 1])
            (seqList [.call 14 (cryptoBaseId + idSampleKemKeyGen) [], .getField 15 14 0, .getField 16 14 1]),
          .randBytes 17 64, .call 18 (cryptoBaseId + idEncodeKEM) [15],
          .call 19 (cryptoBaseId + idPrimSigSign) [6, 18, 17],
          .mkTuple 20 [1, 2, 8, 9, 16, 15], .mkCons 3 20 3, .setField 0 0 2 3,
          .getField 20 0 11, .constNat 21 1, .natOp 20 .add 20 21, .setField 0 0 11 20,
          .constNat 21 (2 ^ 32), .natOp 22 .mod 2 21, .constUnit 21, .mkTag 21 0 21,
          .mkTuple 23 [15, 19], .mkTuple 23 [22, 23], .mkTuple 23 [21, 23],
          .mkTuple 23 [12, 23], .mkTuple 23 [9, 23], .mkTuple 23 [22, 23], .mkTuple 23 [7, 23],
          .mkTag 23 4 23, .mkTuple 0 [0, 23]]) ]) ]⟩

@[expose] def handleGenOPKFn : FFunc := ⟨4, 12, seqList [
  .getField 4 0 3, .call 5 idFindOpkByKey [4, 1, 2, 3], .getTag 6 5, .constNat 7 1, .natOp 8 .eq 6 7,
  .ifTrue 8 (mkRespNone 0 0 9 10)
    (seqList [.randBytes 5 32, .call 6 (cryptoBaseId + idPrimX25519Base) [5],
      .constBool 7 false, .mkTuple 8 [1, 2, 3, 5, 6, 7], .mkCons 4 8 4, .setField 0 0 3 4,
      .mkTag 9 2 6, .mkTuple 0 [0, 9]]) ]⟩

@[expose] def handleInitiateFn (sIdxEff : Nat) : FFunc := ⟨6, 24, seqList [
  .getField 6 5 0, .getField 7 5 1, .getField 7 7 1, .getField 8 7 0,
  .getField 7 7 1, .getField 9 7 0, .getField 7 7 1, .getField 10 7 0,
  .getField 7 7 1, .getField 7 7 1, .getField 11 7 0, .getField 12 7 1,
  .getTag 13 10, .constNat 14 1, .natOp 15 .eq 13 14,
  .ifTrue 1 (.mov 16 15) (.boolNot 16 15),
  .ifTrue 16 (seqList [
    .mkTuple 17 [3, 4], .ifTrue 1 (.mkTag 17 0 17) (.mkTag 17 1 17),
    .getField 18 0 4, .call 18 idFindSessBySid [18, 17], .getTag 13 18, .natOp 15 .eq 13 14,
    .ifTrue 15 (mkContNone 0 0 22 23) (seqList [
      .getField 18 0 1, .call 19 idFindPrinById [18, 3], .getTag 13 19, .natOp 15 .eq 13 14,
      .ifTrue 15 (seqList [
        .getPay 19 19, .getField 20 0 2, .getField 21 0 3, .getField 22 0 10,
        .call 15 idKoskBundleOk [18, 20, 21, 22, 5],
        .ifTrue 15 (seqList [
          .call 20 idFindHonestPrin [18, 6], .getTag 13 20, .natOp 15 .eq 13 14,
          .ifTrue 15 (seqList [.getPay 20 20, .getField 20 20 2]) (.mov 20 6),
          .call 15 (cryptoBaseId + idCheckBundleSigs) [20, 8, 9, 11, 12],
          .ifTrue 15 (seqList [
            .ifTrue 2 (seqList [.getField 20 0 12, .constNat 21 sIdxEff, .natOp 15 .eq 20 21]) (.constBool 15 false),
            .ifTrue 15 (seqList [
              .mkTuple 20 [17, 5, 19], .mkTag 20 1 20,
              .getField 21 0 14, .setField 21 21 2 11, .setField 21 21 3 20,
              .setField 0 0 14 21, .mkTuple 22 [0, 11], .mkTag 0 1 22])
              (seqList [
                .randBytes 20 32, .randBytes 21 32,
                .call 22 (cryptoBaseId + idPrimKemEncaps) [11, 21],
                .getTag 13 22, .natOp 15 .eq 13 14,
                .ifTrue 15 (seqList [
                  .getPay 22 22, .getField 21 22 0, .getField 23 22 1,
                  .call 22 idFinishInitiate [0, 17, 5, 19, 20, 21, 23], .mkTag 0 0 22])
                  (seqList [.getField 20 0 12, .natOp 20 .add 20 14, .setField 0 0 12 20,
                    mkContNone 0 0 22 23])])
          ]) (mkContNone 0 0 22 23)
        ]) (mkContNone 0 0 22 23)
      ]) (mkContNone 0 0 22 23) ])
  ]) (mkContNone 0 0 22 23) ]⟩

@[expose] def acceptFinishFn : FFunc := ⟨3, 29, seqList [
  .getField 3 2 0, .getField 4 2 1, .getField 5 2 2, .getField 6 2 3,
  .getField 7 2 4, .getField 8 2 5, .getField 9 2 6,
  .getField 10 9 0, .getField 21 9 1, .getField 11 21 0, .getField 21 21 1,
  .getField 12 21 0, .getField 21 21 1, .getField 21 21 1, .getField 13 21 0, .getField 14 21 1,
  .call 15 (cryptoBaseId + idPrimIsCanonical) [11],
  .ifTrue 15 (seqList [
    .constNat 16 32, .constZeroBytes 16 16,
    .getField 17 7 2, .call 18 (cryptoBaseId + idPrimX25519) [17, 10], .bytesEq 15 18 16, .boolNot 15 15,
    .ifTrue 15 (seqList [
      .getField 19 6 1, .call 19 (cryptoBaseId + idPrimX25519) [19, 11], .bytesEq 15 19 16, .boolNot 15 15,
      .ifTrue 15 (seqList [
        .call 20 (cryptoBaseId + idPrimX25519) [17, 11], .bytesEq 15 20 16, .boolNot 15 15,
        .ifTrue 15 (seqList [
          .ifTrue 1 (seqList [.getField 21 8 3, .call 22 (cryptoBaseId + idPrimX25519) [21, 11],
            .bytesEq 15 22 16, .boolNot 15 15, .mkTag 21 1 22])
            (seqList [.constBool 15 true, .constUnit 22, .mkTag 21 0 22]),
          .ifTrue 15 (seqList [
            .getField 22 7 4, .call 22 (cryptoBaseId + idPrimKemDecaps) [22, 14],
            .getTag 23 22, .constNat 24 1, .natOp 15 .eq 23 24,
            .ifTrue 15 (seqList [
              .getPay 22 22, .call 23 (cryptoBaseId + idBuildSecrets) [18, 19, 20, 21, 22],
              .getField 24 0 9, .call 24 idEvalRo [24, 23], .getField 23 24 0, .getField 24 24 1,
              .ifTrue 1 (seqList [
                .getField 25 0 3, .call 25 idMapConsumeOpk [25, 3, 4, 5], .setField 0 0 3 25,
                .mkTuple 25 [3, 4, 5], .getField 26 0 6, .mkCons 26 25 26, .setField 0 0 6 26,
                .getField 25 8 4, .mkTag 25 1 25,
                .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 2 26])
                (seqList [
                  .mkTuple 25 [3, 4, 5], .getField 26 0 7, .mkCons 26 25 26, .setField 0 0 7 26,
                  .constUnit 25, .mkTag 25 0 25,
                  .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 3 26]),
              .mkTuple 27 [3, 13, 12, 11], .getField 28 0 8, .mkCons 28 27 28, .setField 0 0 8 28,
              .setField 0 0 9 24,
              .getField 27 0 13, .mkCons 27 14 27, .setField 0 0 13 27,
              .getField 27 0 1, .call 27 idFindHonestPrin [27, 10],
              .getTag 27 27, .constNat 28 1, .natOp 27 .eq 27 28,
              .getField 18 6 2, .getField 19 7 3, .getField 20 7 5, .constBool 28 false,
              .mkTuple 24 [26, 18, 19, 25, 20, 10, 11, 14, 27, 23, 23, 28, 28],
              .getField 25 0 4, .call 25 idFindPartner [25, 24],
              .getTag 26 25, .constNat 28 1, .natOp 26 .eq 26 28,
              .ifTrue 26 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) []),
              .setField 24 24 10 25, .getField 25 0 5, .mkCons 25 24 25, .setField 0 0 5 25,
              .ifTrue 27 (seqList [.constUnit 26, .mkTag 26 7 26]) (.mkTag 26 8 23),
              .mkTuple 0 [0, 26]]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)])
          (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26)]) (mkRespNone 0 0 25 26) ]⟩

@[expose] def handleAcceptFn : FFunc := ⟨6, 24, seqList [
  .getField 6 5 0, .getField 15 5 1, .getField 7 15 0, .getField 15 15 1,
  .getField 8 15 0, .getField 15 15 1, .getField 9 15 0, .getField 15 15 1, .getField 10 15 0,
  .constNat 11 (2 ^ 32), .natOp 12 .mod 3 11, .natOp 13 .eq 8 12,
  .ifTrue 13 (.natOp 13 .eq 10 12) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 6, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
  .ifTrue 13 (seqList [.bytesLen 14 7, .constNat 15 32, .natOp 13 .eq 14 15]) .skip,
  .ifTrue 13 (.ifTrue 1 (seqList [.getTag 14 9, .constNat 15 1, .natOp 13 .eq 14 15,
      .ifTrue 13 (seqList [.getPay 14 9, .natOp 15 .mod 4 11, .natOp 13 .eq 14 15]) .skip])
    (seqList [.getTag 14 9, .constNat 15 0, .natOp 13 .eq 14 15])) .skip,
  .ifTrue 13 (seqList [
    .ifTrue 1 (.getField 14 0 6) (.getField 14 0 7),
    .call 15 idHasTriple [14, 2, 3, 4], .boolNot 13 15,
    .ifTrue 13 (seqList [
      .getField 14 0 1, .call 15 idFindHonestPrin [14, 6],
      .getTag 16 15, .constNat 17 1, .natOp 13 .eq 16 17,
      .ifTrue 13 .skip (seqList [.getField 16 0 10, .call 13 idIsAdvReg [16, 6]]),
      .ifTrue 13 (seqList [
        .call 18 idFindPrinById [14, 2], .getTag 16 18, .natOp 13 .eq 16 17,
        .ifTrue 13 (seqList [
          .getPay 18 18, .getField 16 0 2, .call 19 idFindSpkByKey [16, 2, 3],
          .getTag 16 19, .natOp 13 .eq 16 17,
          .ifTrue 13 (seqList [
            .getPay 19 19,
            .ifTrue 1 (seqList [.getField 16 0 3, .call 20 idFindOpkByKey [16, 2, 3, 4],
              .getTag 16 20, .natOp 13 .eq 16 17,
              .ifTrue 13 (seqList [.getPay 20 20, .getField 16 20 5, .boolNot 13 16]) .skip])
              (seqList [.constUnit 20, .constBool 13 true]),
            .ifTrue 13 (seqList [
              .getField 16 0 8, .call 15 idHasSeenKyber [16, 2, 10, 8, 7], .boolNot 13 15,
              .ifTrue 13 (seqList [.mkTuple 21 [2, 3, 4, 18, 19, 20, 5], .call 0 idAcceptFinish [0, 1, 21]])
                (mkRespNone 0 0 22 23)]) (mkRespNone 0 0 22 23)]) (mkRespNone 0 0 22 23)])
          (mkRespNone 0 0 22 23)]) (mkRespNone 0 0 22 23)]) (mkRespNone 0 0 22 23)]) (mkRespNone 0 0 22 23) ]⟩

@[expose] def handleTestSessFn : FFunc := ⟨2, 14, seqList [
  .getField 2 0 4, .call 3 idFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [
    .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
    .getField 8 3 12, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
    .ifTrue 7 (seqList [.constBool 9 true, .call 2 idMapMarkSess [2, 1, 9], .setField 0 0 4 2,
      .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10), .mkTag 11 8 11, .mkTuple 0 [0, 11]])
      (mkRespNone 0 0 12 13)])
    (seqList [
      .getField 2 0 5, .call 3 idFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [
        .getPay 3 3, .getField 7 3 8, .getField 8 3 11, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
        .getField 8 3 12, .boolNot 8 8, .ifTrue 7 (.mov 7 8) .skip,
        .ifTrue 7 (seqList [.constBool 9 true, .call 2 idMapMarkSess [2, 1, 9], .setField 0 0 5 2,
          .getField 10 0 0, .ifTrue 10 (.getField 11 3 9) (.getField 11 3 10), .mkTag 11 8 11, .mkTuple 0 [0, 11]])
          (mkRespNone 0 0 12 13)]) (mkRespNone 0 0 12 13)]) ]⟩

@[expose] def handleRevealSessFn : FFunc := ⟨2, 14, seqList [
  .getField 2 0 4, .call 3 idFindSessBySid [2, 1], .getTag 4 3, .constNat 5 1, .natOp 6 .eq 4 5,
  .ifTrue 6 (seqList [.getPay 3 3, .getField 7 3 11,
    .ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false, .call 2 idMapMarkSess [2, 1, 9],
      .setField 0 0 4 2, .getField 11 3 9, .mkTag 11 8 11, .mkTuple 0 [0, 11]])])
    (seqList [.getField 2 0 5, .call 3 idFindSessBySid [2, 1], .getTag 4 3, .natOp 6 .eq 4 5,
      .ifTrue 6 (seqList [.getPay 3 3, .getField 7 3 11,
        .ifTrue 7 (mkRespNone 0 0 12 13) (seqList [.constBool 9 false, .call 2 idMapMarkSess [2, 1, 9],
          .setField 0 0 5 2, .getField 11 3 9, .mkTag 11 8 11, .mkTuple 0 [0, 11]])])
        (mkRespNone 0 0 12 13)]) ]⟩

@[expose] def handleRegisterKeyFn : FFunc := ⟨2, 10, seqList [
  .bytesLen 2 1, .constNat 3 32, .natOp 4 .eq 2 3,
  .ifTrue 4 (seqList [.call 5 (cryptoBaseId + idPrimX25519Base) [1],
    .call 6 (cryptoBaseId + idPrimPow8) [5], .getField 7 0 10, .mkCons 7 6 7, .setField 0 0 10 7,
    .mkTag 8 2 5, .mkTuple 0 [0, 8]]) (mkRespNone 0 0 8 9) ]⟩

@[expose] def handleRevealSpkSkFn : FFunc := ⟨3, 10, seqList [
  .getField 3 0 2, .call 4 idFindSpkByKey [3, 1, 2], .getTag 5 4, .constNat 6 1, .natOp 7 .eq 5 6,
  .ifTrue 7 (seqList [.getPay 4 4, .getField 8 4 2, .mkTag 8 10 8, .mkTuple 0 [0, 8]]) (mkRespNone 0 0 8 9) ]⟩

@[expose] def dispatchFn : FFunc := ⟨3, 14, seqList [
  .getTag 3 1, .getPay 4 1,
  .constNat 5 9, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 0 9, .call 8 idEvalRo [7, 4], .getField 9 8 0, .getField 10 8 1,
    .setField 0 0 9 10, .mkTag 9 8 9, .mkTuple 11 [0, 9], .mkTag 0 0 11]) (seqList [
  .constNat 5 0, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.call 7 idHandleInitPrin [0, 4], .mkTag 0 0 7]) (seqList [
  .constNat 5 1, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.call 7 idHandleCorruptIK [0, 4], .mkTag 0 0 7]) (seqList [
  .constNat 5 2, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .call 9 idHandleGenSPK [0, 7, 8], .mkTag 0 0 9]) (seqList [
  .constNat 5 3, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .call 11 idHandleGenOPK [0, 7, 9, 10], .mkTag 0 0 11]) (seqList [
  .constNat 5 4, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .constBool 11 true, .call 0 idHandleInitiate [0, 11, 2, 7, 9, 10]]) (seqList [
  .constNat 5 5, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 10 8 1,
    .constBool 11 false, .call 0 idHandleInitiate [0, 11, 2, 7, 9, 10]]) (seqList [
  .constNat 5 6, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 8 8 1,
    .getField 10 8 0, .getField 11 8 1, .constBool 12 true,
    .call 13 idHandleAccept [0, 12, 7, 9, 10, 11], .mkTag 0 0 13]) (seqList [
  .constNat 5 7, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.getField 7 4 0, .getField 8 4 1, .getField 9 8 0, .getField 8 8 1,
    .getField 10 8 0, .getField 11 8 1, .constBool 12 false,
    .call 13 idHandleAccept [0, 12, 7, 9, 10, 11], .mkTag 0 0 13]) (seqList [
  .constNat 5 8, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.call 7 idHandleTestSess [0, 4], .mkTag 0 0 7]) (seqList [
  .constNat 5 10, .natOp 6 .eq 3 5,
  .ifTrue 6 (mkContNone 0 0 7 8) (seqList [
  .constNat 5 11, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.call 7 idHandleRevealSess [0, 4], .mkTag 0 0 7]) (seqList [
  .constNat 5 12, .natOp 6 .eq 3 5,
  .ifTrue 6 (seqList [.call 7 idHandleRegisterKey [0, 4], .mkTag 0 0 7]) (seqList [
  .getField 7 4 0, .getField 8 4 1, .call 9 idHandleRevealSpkSk [0, 7, 8], .mkTag 0 0 9
  ])])])])])])])])])])])])])]⟩

/-! ## 4. The 6 Coroutine Entry Functions (`67..72`) & `shcrFProg` -/

/-- Entry 1 (`init`): takes `(pk, sk)` decoded via `shcrIn1Schema`, initializes SH-CR state. -/
@[expose] def initFn : FFunc := ⟨1, 12, seqList [
  .getField 1 0 0, .getField 2 0 1,
  .randBytes 3 1, .constNat 4 0, .bytesAt 5 3 4, .constNat 6 2, .natOp 5 .mod 5 6,
  .constNat 6 1, .natOp 7 .eq 5 6,
  .mkNil 8, .constUnit 9, .mkTag 10 0 9, .constBytesLit 11 [],
  .mkTuple 9 [1, 2, 1, 10, 11, 11],
  .mkTuple 0 [7, 8, 8, 8, 8, 8, 8, 8, 8, 10, 8, 4, 4, 8, 9] ]⟩

/-- Entry 2 (`handle1`): runs one Stage-1 query; returns `continue(st', resp)` or `pause(st', pk)`. -/
@[expose] def handle1Fn : FFunc := ⟨2, 4, seqList [.constBool 2 true, .call 0 idDispatch [0, 1, 2]]⟩

/-- Entry 3 (`onHalt1`): adversary halted before pausing; returns `(st, fallbackPk)`. -/
@[expose] def onHalt1Fn : FFunc := ⟨1, 4, seqList [.getField 1 0 14, .getField 2 1 0, .mkTuple 0 [0, 2]]⟩

/-- Entry 4 (`resume`): takes `(savedSt, (ss, ct))`; returns `continue(st', resp)` or `done(ct')`. -/
@[expose] def resumeFn : FFunc := ⟨2, 16, seqList [
  .getField 2 1 0, .getField 3 1 1, .getField 4 0 14, .getField 5 4 3,
  .getTag 6 5, .constNat 7 0, .natOp 8 .eq 6 7,
  .ifTrue 8 (seqList [.getField 9 4 0, .getField 10 4 1, .getField 11 4 2, .getField 12 0 13,
    .call 13 idExtractColliding [9, 10, 11, 2, 3, 12], .mkTag 0 1 13])
    (seqList [.getPay 5 5, .getField 9 5 0, .getField 10 5 1, .getField 11 5 2,
      .constUnit 12, .mkTag 12 0 12, .setField 4 4 3 12, .setField 4 4 4 2, .setField 4 4 5 3,
      .setField 0 0 14 4, .randBytes 13 32,
      .call 14 idFinishInitiate [0, 9, 10, 11, 13, 2, 3], .mkTag 0 0 14]) ]⟩

/-- Entry 5 (`handle2`): runs one Stage-2 query after resume; returns `(st', resp)`. -/
@[expose] def handle2Fn : FFunc := ⟨2, 4, seqList [.constBool 2 false, .call 3 idDispatch [0, 1, 2], .getPay 0 3]⟩

/-- Entry 6 (`finish`): takes `(st, advOut)`, extracts colliding ciphertext `ct'`. -/
@[expose] def finishFn : FFunc := ⟨2, 10, seqList [
  .getField 2 0 14, .getField 3 2 0, .getField 4 2 1, .getField 5 2 2,
  .getField 6 2 4, .getField 7 2 5, .getField 8 0 13,
  .call 0 idExtractColliding [3, 4, 5, 6, 7, 8] ]⟩

@[expose] def shcrTailFns (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) : Array FFunc :=
  #[ revListFn, sidEqFn, findPrinByIdFn, findSpkByKeyFn, findOpkByKeyFn, hasTripleFn,
     hasSeenKyberFn, hasBytesFn, findHonestPrinFn, isGameSpkFn, isGameOpkFn, isAdvRegFn,
     koskBundleOkFn, sessionPartnerFn, findPartnerFn, findSessBySidFn, mapCorruptPrinFn,
     mapConsumeOpkFn, mapMarkSessFn, evalRoFn, extractCollidingFn b.q_total, finishInitiateFn,
     handleInitPrinFn, handleCorruptIKFn, handleGenSPKFn (effHasTb tb? b) (effTbVal tb? b),
     handleGenOPKFn, handleInitiateFn (effSIdx sIdx b), acceptFinishFn, handleAcceptFn,
     handleTestSessFn, handleRevealSessFn, handleRegisterKeyFn, handleRevealSpkSkFn,
     dispatchFn, initFn, handle1Fn, onHalt1Fn, resumeFn, handle2Fn, finishFn ]

/-- Pure `FunVM` program for the PQXDH `KeyInd` SH-CR 2-stage reduction (`73` functions). -/
@[expose] def shcrFProg (tb? : Option Nat) (sIdx : Nat) (_S : Setup) (b : QueryBudget) : FProg :=
  avlFns avlBaseId ++ cryptoFns cryptoBaseId ++ shcrTailFns tb? sIdx b

theorem shcrFProg_array_size (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    Array.size (shcrFProg tb? sIdx S b) = shcrFProgCount := by
  have h1 : (avlFns avlBaseId).size = 5 := rfl
  have h2 : Array.size (cryptoFns cryptoBaseId) = 28 := cryptoFns_size cryptoBaseId
  have h3 : (shcrTailFns tb? sIdx b).size = 40 := rfl
  simp only [shcrFProg, Array.size_append, h1, h2, h3]; rfl

theorem shcrFProg_hasAvlFns (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    HasAvlFns (shcrFProg tb? sIdx S b) avlBaseId := by
  intro i hi
  have h1 : (avlFns avlBaseId).size = 5 := rfl
  have h2 : Array.size (cryptoFns cryptoBaseId) = 28 := cryptoFns_size cryptoBaseId
  have h12 : (avlFns avlBaseId ++ cryptoFns cryptoBaseId).size = 33 := by
    rw [Array.size_append, h1, h2]
  have hi5 : i < (avlFns avlBaseId).size := hi
  unfold shcrFProg
  rw [Array.getElem?_append_left
        (by rw [h12]; simp only [avlBaseId, Nat.zero_add]; exact Nat.lt_trans hi5 (by decide)),
      Array.getElem?_append_left (by simp only [avlBaseId, Nat.zero_add]; exact hi5)]
  simp only [avlBaseId, Nat.zero_add]
  exact Array.getElem?_eq_getElem hi5

theorem shcrFProg_cryptoInstalled (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    CryptoInstalled cryptoBaseId (shcrFProg tb? sIdx S b) := by
  intro i hi
  have h1 : (avlFns avlBaseId).size = 5 := rfl
  have h2 : Array.size (cryptoFns cryptoBaseId) = 28 := cryptoFns_size cryptoBaseId
  have h12 : (avlFns avlBaseId ++ cryptoFns cryptoBaseId).size = 33 := by
    rw [Array.size_append, h1, h2]
  have hi28 : i < 28 := by rw [← h2]; exact hi
  unfold shcrFProg
  rw [Array.getElem?_append_left
        (by rw [h12]; simp only [cryptoBaseId]; exact Nat.add_lt_add_left hi28 5),
      Array.getElem?_append_right
        (by rw [h1]; simp only [cryptoBaseId]; exact Nat.le_add_right 5 i)]
  simp only [h1, cryptoBaseId, Nat.add_sub_cancel_left]
  exact Array.getElem?_eq_getElem hi

theorem shcrFProg_getElem_tail (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget)
    {k : Nat} (hk : k < 40) :
    (shcrFProg tb? sIdx S b)[33 + k]? = some (shcrTailFns tb? sIdx b)[k] := by
  have h1 : (avlFns avlBaseId).size = 5 := rfl
  have h2 : Array.size (cryptoFns cryptoBaseId) = 28 := cryptoFns_size cryptoBaseId
  have h12 : (avlFns avlBaseId ++ cryptoFns cryptoBaseId).size = 33 := by
    rw [Array.size_append, h1, h2]
  have h3 : (shcrTailFns tb? sIdx b).size = 40 := rfl
  unfold shcrFProg
  rw [Array.getElem?_append_right (by rw [h12]; exact Nat.le_add_right 33 k)]
  simp only [h12, Nat.add_sub_cancel_left]
  exact Array.getElem?_eq_getElem (by rw [h3]; exact hk)

/-! ## 5. Constant AST Size & Static Well-Formedness (`FProg.size`, `FProg.wf`) -/

/-- Exact fixed AST size constant of `shcrFProg`, independent of `tb?`, `sIdx`, `S`, and `b`. -/
@[expose] def shcrFProgSizeConst : Nat :=
  FProg.size (shcrFProg none 0 ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)

private theorem handleGenSPKFn_size (hasTb : Bool) (tbVal : Nat) :
    (handleGenSPKFn hasTb tbVal).body.size = (handleGenSPKFn false 0).body.size := by
  cases hasTb <;> rfl

/-- `shcrFProg` has constant AST size `shcrFProgSizeConst` (`O(1)` independent of `tb?, sIdx, S, b`). -/
theorem shcrFProg_size (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    FProg.size (shcrFProg tb? sIdx S b) = shcrFProgSizeConst := by
  unfold shcrFProgSizeConst FProg.size
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  simp only [shcrFProg, shcrTailFns, Array.toList_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have h1 : (extractCollidingFn b.q_total).body.size = (extractCollidingFn 0).body.size := rfl
  have h2 := handleGenSPKFn_size (effHasTb tb? b) (effTbVal tb? b)
  have h3 : (handleInitiateFn (effSIdx sIdx b)).body.size = (handleInitiateFn 0).body.size := rfl
  have h4 : (handleGenSPKFn (effHasTb none ⟨0, 0, 0, 0⟩) (effTbVal none ⟨0, 0, 0, 0⟩)).body.size =
      (handleGenSPKFn false 0).body.size := rfl
  have h5 : (handleInitiateFn (effSIdx 0 ⟨0, 0, 0, 0⟩)).body.size =
      (handleInitiateFn 0).body.size := rfl
  rw [h1, h2, h3, h4, h5]

private def shcrArities : Array Nat :=
  #[ 1, 4, 4, 2, 3,
     2, 1, 1, 1, 1, 3, 3, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 3, 3, 1, 1, 2, 5, 1, 2, 0, 0, 5,
     1, 2, 2, 3, 4, 4, 5, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 4, 3, 2,
     6, 7, 2, 2, 3, 4, 6, 3, 6, 2, 2, 2, 3, 3, 1, 2, 1, 2, 2, 2 ]

private theorem shcrFProg_arities (tb? : Option Nat) (sIdx : Nat) (S : Setup) (b : QueryBudget) :
    (shcrFProg tb? sIdx S b).map FFunc.arity = shcrArities := by
  apply Array.toList_inj.mp
  rw [Array.toList_map]
  simp only [shcrFProg, Array.toList_append, List.map_append, avlFns, cryptoFns, shcrTailFns,
    List.map_cons, List.map_nil]
  rfl

private def stmtConstBound : FStmt → Nat
  | .seq s1 s2 | .ifTrue _ s1 s2 => max (stmtConstBound s1) (stmtConstBound s2)
  | .whileTrue _ b => stmtConstBound b
  | .constNat _ n | .getField _ _ n | .setField _ _ n _ | .mkTag _ n _ | .randBytes _ n => n
  | .constBytesLit _ bs => bs.length
  | .mkTuple _ args => args.length
  | _ => 0

private def stmtArityVarOk (arities : Array Nat) (nLocals : Nat) : FStmt → Bool
  | .skip => true
  | .seq s1 s2 => stmtArityVarOk arities nLocals s1 && stmtArityVarOk arities nLocals s2
  | .mov d s | .constZeroBytes d s | .boolNot d s | .getTag d s | .getPay d s | .isNil d s
  | .head d s | .tail d s | .bytesLen d s | .bytesOfByte d s | .getField d s _ | .mkTag d _ s =>
      decide (d < nLocals ∧ s < nLocals)
  | .constUnit d | .constBool d _ | .mkNil d | .constNat d _ | .randBytes d _ | .constBytesLit d _ =>
      decide (d < nLocals)
  | .natOp d _ a b | .mkCons d a b | .bytesEq d a b | .bytesLt d a b | .bytesConcat d a b
  | .bytesXor d a b | .bytesAt d a b | .setField d a _ b =>
      decide (d < nLocals ∧ a < nLocals ∧ b < nLocals)
  | .mkTuple d args => decide (d < nLocals ∧ listVarBound args ≤ nLocals)
  | .bytesSlice d s o l => decide (d < nLocals ∧ s < nLocals ∧ o < nLocals ∧ l < nLocals)
  | .ifTrue c sT sE =>
      decide (c < nLocals) && stmtArityVarOk arities nLocals sT && stmtArityVarOk arities nLocals sE
  | .whileTrue c body => decide (c < nLocals) && stmtArityVarOk arities nLocals body
  | .call d fnId args =>
      decide (d < nLocals ∧ listVarBound args ≤ nLocals) &&
        match arities[fnId]? with | some ar => decide (args.length = ar) | none => false
  | .oracle _ _ _ _ _ _ => false

private theorem stmtWf_of_arityVarOk {arities : Array Nat} {w nLocals : Nat} :
    ∀ s, stmtArityVarOk arities nLocals s = true → Fits w (stmtConstBound s) →
      s.wf arities w nLocals := by
  intro s
  induction s with
  | skip => intro _ _; exact ⟨Nat.zero_le _, trivial⟩
  | seq s1 s2 ih1 ih2 =>
    intro h hB; simp only [stmtArityVarOk, Bool.and_eq_true] at h; simp only [stmtConstBound] at hB
    exact FStmt.wf_seq.mpr ⟨ih1 h.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hB),
      ih2 h.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hB)⟩
  | ifTrue c sT sE ihT ihE =>
    intro h hB; simp only [stmtArityVarOk, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [stmtConstBound] at hB
    exact FStmt.wf_ifTrue.mpr ⟨h.1.1, ihT h.1.2 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hB),
      ihE h.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hB)⟩
  | whileTrue c body ihB =>
    intro h hB; simp only [stmtArityVarOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact FStmt.wf_whileTrue.mpr ⟨h.1, ihB h.2 hB⟩
  | call d fnId args =>
    intro h _; simp only [stmtArityVarOk, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hget : arities[fnId]? with
    | none => simp [hget] at h
    | some ar => simp only [hget, decide_eq_true_eq] at h; exact ⟨Nat.max_le.mpr h.1, ar, hget, h.2⟩
  | oracle => intro h _; simp [stmtArityVarOk] at h
  | constNat d n | randBytes d n | constBytesLit d n =>
    intro h hB; simp only [stmtArityVarOk, decide_eq_true_eq] at h; exact ⟨h, hB⟩
  | mkTuple d args => intro h hB; simp only [stmtArityVarOk, decide_eq_true_eq] at h; exact ⟨Nat.max_le.mpr h, hB⟩
  | getField d s idx | mkTag d idx s =>
    intro h hB; simp only [stmtArityVarOk, decide_eq_true_eq] at h; exact ⟨Nat.succ_le_iff.mpr (Nat.max_lt.mpr h), hB⟩
  | setField d s idx v =>
    intro h hB; simp only [stmtArityVarOk, decide_eq_true_eq] at h
    exact ⟨Nat.succ_le_iff.mpr (Nat.max_lt.mpr ⟨h.1, Nat.max_lt.mpr h.2⟩), hB⟩
  | constUnit d | constBool d _ | mkNil d =>
    intro h _; simp only [stmtArityVarOk, decide_eq_true_eq] at h; exact ⟨h, trivial⟩
  | mov d s | constZeroBytes d s | boolNot d s | getTag d s | getPay d s | isNil d s
  | head d s | tail d s | bytesLen d s | bytesOfByte d s =>
    intro h _; simp only [stmtArityVarOk, decide_eq_true_eq] at h; exact ⟨Nat.succ_le_iff.mpr (Nat.max_lt.mpr h), trivial⟩
  | natOp d _ a b | mkCons d a b | bytesEq d a b | bytesLt d a b | bytesConcat d a b
  | bytesXor d a b | bytesAt d a b =>
    intro h _; simp only [stmtArityVarOk, decide_eq_true_eq] at h
    exact ⟨Nat.succ_le_iff.mpr (Nat.max_lt.mpr ⟨h.1, Nat.max_lt.mpr h.2⟩), trivial⟩
  | bytesSlice d s o l =>
    intro h _; simp only [stmtArityVarOk, decide_eq_true_eq] at h
    exact ⟨Nat.succ_le_iff.mpr (Nat.max_lt.mpr ⟨h.1, Nat.max_lt.mpr ⟨h.2.1, Nat.max_lt.mpr h.2.2⟩⟩), trivial⟩

private def shcrTailZero : Array FFunc := shcrTailFns none 0 ⟨0, 0, 0, 0⟩

private def ffuncOkCheck (f : FFunc) : Bool :=
  decide (1 ≤ f.nLocals ∧ f.arity ≤ f.nLocals ∧ f.nLocals ≤ 2 ^ 32 ∧
    stmtConstBound f.body ≤ 2 ^ 32) &&
  stmtArityVarOk shcrArities f.nLocals f.body

set_option maxRecDepth 2048 in
private theorem shcrTailZero_ok : shcrTailZero.toList.all ffuncOkCheck = true := by decide

private theorem fits_max_of_fits {w a b : Nat} (ha : Fits w a) (hb : Fits w b) : Fits w (max a b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

private theorem le_max_left_of_le {a b c : Nat} (h : a ≤ b) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

private theorem extractCollidingFn_arityVarOk (qMax : Nat) :
    stmtArityVarOk shcrArities 15 (extractCollidingFn qMax).body = true := by
  change stmtArityVarOk shcrArities 15 (extractCollidingFn 0).body = true; decide

private theorem extractCollidingFn_constBound (qMax : Nat) :
    stmtConstBound (extractCollidingFn qMax).body ≤ max (2 ^ 32) qMax := by
  dsimp only [extractCollidingFn, seqList, stmtConstBound, List.length_cons, List.length_nil]
  repeat (first | apply Nat.max_le.mpr; constructor | exact Nat.le_max_right _ _ | exact le_max_left_of_le (by decide))

private theorem handleGenSPKFn_arityVarOk (hasTb : Bool) (tbVal : Nat) :
    stmtArityVarOk shcrArities 24 (handleGenSPKFn hasTb tbVal).body = true := by
  cases hasTb <;> (change stmtArityVarOk shcrArities 24 (handleGenSPKFn false 0).body = true; decide)

private theorem handleGenSPKFn_constBound (hasTb : Bool) (tbVal : Nat) :
    stmtConstBound (handleGenSPKFn hasTb tbVal).body ≤ max (2 ^ 32) tbVal := by
  cases hasTb <;> (
    dsimp only [handleGenSPKFn, mkRespNone, seqList, stmtConstBound, List.length_cons, List.length_nil]
    repeat (first | apply Nat.max_le.mpr; constructor | exact Nat.le_max_right _ _ | exact le_max_left_of_le (by decide)))

private theorem handleInitiateFn_arityVarOk (sIdxEff : Nat) :
    stmtArityVarOk shcrArities 24 (handleInitiateFn sIdxEff).body = true := by
  change stmtArityVarOk shcrArities 24 (handleInitiateFn 0).body = true; decide

private theorem handleInitiateFn_constBound (sIdxEff : Nat) :
    stmtConstBound (handleInitiateFn sIdxEff).body ≤ max (2 ^ 32) sIdxEff := by
  dsimp only [handleInitiateFn, mkContNone, seqList, stmtConstBound, List.length_cons, List.length_nil]
  repeat (first | apply Nat.max_le.mpr; constructor | exact Nat.le_max_right _ _ | exact le_max_left_of_le (by decide))

private theorem shcrTailZero_wf_at {w : Nat} (hw : 64 ≤ w) (k : Nat) (hk : k < 40) :
    (shcrTailZero[k]'hk).wf shcrArities w := by
  have hmem : shcrTailZero[k]'hk ∈ shcrTailZero.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hk)
  have hok := List.all_eq_true.mp shcrTailZero_ok _ hmem
  simp only [ffuncOkCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hok.1.2.1, fits_of_le_pow32 hw hok.1.2.2.1,
    stmtWf_of_arityVarOk _ hok.2 (fits_of_le_pow32 hw hok.1.2.2.2)⟩

private theorem shcrTailFns_size (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget) :
    (shcrTailFns tb? sIdx b).size = 40 := rfl

private theorem shcrTailFns_eq_zero_at (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (k : Nat) (hk : k < 40) (h20 : k ≠ 20) (h24 : k ≠ 24) (h26 : k ≠ 26) :
    (shcrTailFns tb? sIdx b)[k]'(by rw [shcrTailFns_size]; exact hk) = shcrTailZero[k]'hk := by
  match k, hk with
  | 20, _ => exact absurd rfl h20 | 24, _ => exact absurd rfl h24 | 26, _ => exact absurd rfl h26
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 21, _ | 22, _ | 23, _ | 25, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _
  | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _ => rfl
  | _ + 40, hk => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 40 _))

private theorem shcrTailFns_get20 (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (hk : 20 < (shcrTailFns tb? sIdx b).size) : (shcrTailFns tb? sIdx b)[20]'hk = extractCollidingFn b.q_total := rfl
private theorem shcrTailFns_get24 (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (hk : 24 < (shcrTailFns tb? sIdx b).size) : (shcrTailFns tb? sIdx b)[24]'hk = handleGenSPKFn (effHasTb tb? b) (effTbVal tb? b) := rfl
private theorem shcrTailFns_get26 (tb? : Option Nat) (sIdx : Nat) (b : QueryBudget)
    (hk : 26 < (shcrTailFns tb? sIdx b).size) : (shcrTailFns tb? sIdx b)[26]'hk = handleInitiateFn (effSIdx sIdx b) := rfl

private theorem shcrTailFns_wf_at {w : Nat} (hw : 64 ≤ w) (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) (k : Nat) (hk : k < 40) :
    ((shcrTailFns tb? sIdx b)[k]'(by rw [shcrTailFns_size]; exact hk)).wf shcrArities w := by
  have f32 : Fits w (2 ^ 32) := fits_of_le_pow32 hw (Nat.le_refl _)
  have fQ : Fits w b.q_total := Nat.lt_of_le_of_lt (Nat.le_succ _) hQ
  have fTb : Fits w (effTbVal tb? b) := Nat.lt_of_le_of_lt (effTbVal_le tb? b) fQ
  have fSi : Fits w (effSIdx sIdx b) := Nat.lt_of_le_of_lt (effSIdx_le sIdx b) hQ
  by_cases h20 : k = 20
  · subst h20; rw [shcrTailFns_get20]
    exact ⟨show 1 ≤ 15 by decide, show 6 ≤ 15 by decide, fits_of_le_pow32 hw (show 15 ≤ 2 ^ 32 by decide),
      stmtWf_of_arityVarOk _ (extractCollidingFn_arityVarOk _)
        (Nat.lt_of_le_of_lt (extractCollidingFn_constBound _) (fits_max_of_fits f32 fQ))⟩
  · by_cases h24 : k = 24
    · subst h24; rw [shcrTailFns_get24]
      exact ⟨show 1 ≤ 24 by decide, show 3 ≤ 24 by decide, fits_of_le_pow32 hw (show 24 ≤ 2 ^ 32 by decide),
        stmtWf_of_arityVarOk _ (handleGenSPKFn_arityVarOk _ _)
          (Nat.lt_of_le_of_lt (handleGenSPKFn_constBound _ _) (fits_max_of_fits f32 fTb))⟩
    · by_cases h26 : k = 26
      · subst h26; rw [shcrTailFns_get26]
        exact ⟨show 1 ≤ 24 by decide, show 6 ≤ 24 by decide, fits_of_le_pow32 hw (show 24 ≤ 2 ^ 32 by decide),
          stmtWf_of_arityVarOk _ (handleInitiateFn_arityVarOk _)
            (Nat.lt_of_le_of_lt (handleInitiateFn_constBound _) (fits_max_of_fits f32 fSi))⟩
      · rw [shcrTailFns_eq_zero_at tb? sIdx b k hk h20 h24 h26]
        exact shcrTailZero_wf_at hw k hk

private theorem shcrFProg_wf_gen {w : Nat} (hw : 64 ≤ w) (tb? : Option Nat) (sIdx : Nat)
    (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) (p : FProg)
    (hLen : Array.size p = shcrFProgCount) (hAvlH : HasAvlFns p avlBaseId)
    (hCryH : CryptoInstalled cryptoBaseId p)
    (hTail : ∀ k (hk : k < 40), p[33 + k]? = some ((shcrTailFns tb? sIdx b)[k]'(by rw [shcrTailFns_size]; exact hk)))
    (hAr : p.map FFunc.arity = shcrArities) : FProg.wf w p := by
  have hAvl := avlFns_wf_of_hasAvlFns hAvlH (fits_of_le_pow32 hw (by decide : avlMaxLocals ≤ 2 ^ 32))
  have hCry := cryptoFns_wf_in (Nat.le_trans (by decide : 20 ≤ 64) hw) hCryH
  refine ⟨by rw [hLen]; exact fits_of_le_pow32 hw (by decide : shcrFProgCount ≤ 2 ^ 32), ?_⟩
  intro i hi
  by_cases h5 : i < 5
  · have hEq : p[i]'hi = (avlFns avlBaseId)[i]'h5 := by
      have hget := hAvlH i h5
      simp only [avlBaseId, Nat.zero_add, Array.getElem?_eq_getElem hi, Option.some.injEq] at hget
      exact hget
    rw [hEq]; exact hAvl i h5
  · by_cases h33 : i < 33
    · have hj : i - 5 < 28 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h5) h33
      have hj' : i - 5 < Array.size (cryptoFns cryptoBaseId) := by rw [cryptoFns_size]; exact hj
      have hEq : p[i]'hi = (cryptoFns cryptoBaseId)[i - 5]'hj' := by
        have hget := hCryH (i - 5) hj'
        have hAdd : cryptoBaseId + (i - 5) = i := Nat.add_sub_cancel' (Nat.le_of_not_lt h5)
        rw [hAdd, Array.getElem?_eq_getElem hi] at hget; exact Option.some.inj hget
      rw [hEq]; exact hCry (i - 5) hj'
    · have hi73 : i < 73 := by rw [hLen] at hi; exact hi
      have hk : i - 33 < 40 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h33) hi73
      have hEq : p[i]'hi = (shcrTailFns tb? sIdx b)[i - 33]'(by rw [shcrTailFns_size]; exact hk) := by
        have hget := hTail (i - 33) hk
        have hAdd : 33 + (i - 33) = i := Nat.add_sub_cancel' (Nat.le_of_not_lt h33)
        rw [hAdd, Array.getElem?_eq_getElem hi] at hget; exact Option.some.inj hget
      rw [hEq, hAr]; exact shcrTailFns_wf_at hw tb? sIdx b hQ (i - 33) hk

/-- Static well-formedness of `shcrFProg` at any word width `w ≥ 64` fitting `b.q_total + 1`. -/
theorem shcrFProg_wf {w : Nat} (hw : 64 ≤ w) (tb? : Option Nat) (sIdx : Nat) (S : Setup)
    (b : QueryBudget) (hQ : Fits w (b.q_total + 1)) : FProg.wf w (shcrFProg tb? sIdx S b) :=
  shcrFProg_wf_gen hw tb? sIdx b hQ (shcrFProg tb? sIdx S b) (shcrFProg_array_size tb? sIdx S b)
    (shcrFProg_hasAvlFns tb? sIdx S b) (shcrFProg_cryptoInstalled tb? sIdx S b)
    (fun _ hk => shcrFProg_getElem_tail tb? sIdx S b hk) (shcrFProg_arities tb? sIdx S b)

/-- Under `RAMWordWindow w` and `RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO`,
`b.q_total + 1` fits in `w` bits, discharging `shcrFProg_wf` directly. -/
theorem fits_qTotal_succ_of_ramWidthOK {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (_hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) : Fits w (b.q_total + 1) := by
  have hPow : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))).mp (Nat.lt_of_succ_le hOK)
  have hQLe : b.q_total + 1 ≤ pqxdhAddrBudget S b T_A nIO := by
    unfold pqxdhAddrBudget SignalPqxdh.Security.Abstract.pqxdhTimeH
    dsimp only
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    refine Nat.le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    unfold MainSecurity.RAMBound.ramTime
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.le_mul_of_pos_left _ (show 0 < MainSecurity.RAMBound.ramQueryIOK by decide))
  have h16 : b.q_total + 1 ≤ 16 * pqxdhAddrBudget S b T_A nIO + nIO + 1 :=
    Nat.le_trans hQLe (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
      (Nat.le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans h16 (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))) hPow

theorem shcrFProg_wf_of_ramWidthOK {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO)
    (tb? : Option Nat) (sIdx : Nat) : FProg.wf w (shcrFProg tb? sIdx S b) :=
  shcrFProg_wf hWin.1 tb? sIdx S b (fits_qTotal_succ_of_ramWidthOK hWin hOK)

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg
