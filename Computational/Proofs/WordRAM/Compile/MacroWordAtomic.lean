/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordSpec
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# `LeafIO` and op-shape bounds for `atomicSig`

**Not trusted.**

* `atomicLeafIO`: the leaf hypothesis `LeafIO (atomicSig ℓ Pt)` of `MacroWordSpec` holds for
  `instSigCodecAtomic` whenever the `Pt` codec has at most `768` bits; in particular for
  `sigCodecAtomicPt ℓ encT decT` (`256` bits, `atomicLeafIO_pt`) and for `Pt = Empty`
  (`atomicLeafIO_empty`). The ratio `768` (bits per unit of `AtomicSort.io`) suffices for every
  sort, including `ghostSt` and `binSt`; no sort needs a larger ratio.
* `OpsShape O Kn`: every op type of `O` is table-free with at most `Kn` nodes; closed under
  `Ops.sum` and monotone in `Kn`. Concrete instances: `atomicPureOps` (`Kn = 54`, attained by
  `spqrStateSplit`'s codomain), `atomicPqxdhOps` (`Kn = 5`), and every composed table of
  `AtomicOps.lean` (`atomicAdapterOps`, `atomicFsOps`, `atomicFig8Ops`, `atomicSessionOps`,
  `atomicE2EOps`) with `Kn = 54`. With `Kn = 54` the `wordMacroSpec_opX_le` factor
  `4 Kn² + 68 Kn + 245` is `15581`; with `Kn = 5` it is `685`.
-/

public section

set_option autoImplicit false

open ReductionDsl (Sig Ty Ops SigCodec atomicSig AtomicSort bits)
open MainSecurity (BitCodec natToBits instBitCodecUnit instBitCodecBool
  instBitCodecNat instBitCodecOption instBitCodecProd instBitCodecSum instBitCodecList
  instBitCodecVector instBitCodecEmpty instBitCodecUInt32 instBitCodecParty instBitCodecPublicKey
  instBitCodecIdentityKey instBitCodecPrivateKey instBitCodecKeyPair instBitCodecChainKey
  instBitCodecMessageKeyGenerator instBitCodecSenderChain instBitCodecReceiverChain
  instBitCodecSessionState instBitCodecGhostState instBitCodecEpochGhost instBitCodecBinState
  instSigCodecAtomic)
open Computational.Proofs.MainSecurity.BitCodecProofs (encodeList)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoVerification.E2E (EpochGhost BinState)

namespace Computational.Proofs.WordRAM.Compile.MacroWordAtomic

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes encode_nat_length_le
  encodeList_const_length encode_vector_const_length)
open Computational.Proofs.WordRAM.Compile.MacroWordSpec (LeafIO)

/-! ## Carrier length lemmas -/

theorem encodeList_le_sum {α : Type} [BitCodec α] (f : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, (BitCodec.encode x).length + 1 ≤ 768 * f x) →
      (BitCodec.encode l).length ≤ 768 * (l.map f).sum + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | x :: xs, h => by
      have ih := encodeList_le_sum f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x List.mem_cons_self
      change (true :: (BitCodec.encode x ++ encodeList xs)).length ≤ _
      change (encodeList xs).length ≤ _ at ih
      rw [List.length_cons, List.length_append, List.map_cons, List.sum_cons]
      omega

theorem opt_le {α : Type} [BitCodec α] (c : Nat) (h : ∀ x : α, (BitCodec.encode x).length ≤ c) :
    ∀ o : Option α, (BitCodec.encode o).length ≤ c + 1
  | none => by change ([false] : List Bool).length ≤ _; simp
  | some x => by
      change (true :: BitCodec.encode x).length ≤ _
      have := h x
      rw [List.length_cons]; omega

theorem party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  change (BitCodec.encode (α := Bool) _).length = 1; rfl

theorem pk_len (k : PublicKey) : (BitCodec.encode k).length = 256 := by
  change (BitCodec.encode (α := List.Vector (BitVec 8) 32) k.bytes).length = 256
  rw [encode_vector_const_length 8 (fun b => by simp)]

theorem idk_len (k : IdentityKey) : (BitCodec.encode k).length = 256 :=
  pk_len k.publicKey

theorem sk_len (k : PrivateKey) : (BitCodec.encode k).length = 256 := by
  change (BitCodec.encode (α := List.Vector (BitVec 8) 32) k.bytes).length = 256
  rw [encode_vector_const_length 8 (fun b => by simp)]

theorem kp_len (k : KeyPair) : (BitCodec.encode k).length = 512 := by
  change (BitCodec.encode k.publicKey ++ BitCodec.encode k.privateKey).length = 512
  rw [List.length_append, pk_len, sk_len]

theorem ck_len (c : ChainKey) : (BitCodec.encode c).length = 288 := by
  change (BitCodec.encode c.key ++ BitCodec.encode c.index).length = 288
  simp

theorem sc_len (c : SenderChain) : (BitCodec.encode c).length = 800 := by
  change (BitCodec.encode c.ratchetKey ++ BitCodec.encode c.chainKey).length = 800
  rw [List.length_append, kp_len, ck_len]

theorem bytes_len (l : List (BitVec 8)) : (BitCodec.encode l).length = l.length * 9 + 1 :=
  encodeList_const_length (α := BitVec 8) 8 (fun b => by simp) l

theorem nat_io (n : Nat) : (BitCodec.encode n).length + 1 ≤ 768 * (bits n / 256 + 1) := by
  have := encode_nat_length_le n
  omega

theorem mkg_len (m : MessageKeyGenerator) :
    (BitCodec.encode m).length = m.seed.length * 9 + 33 := by
  change (BitCodec.encode m.seed ++ BitCodec.encode m.counter).length = _
  rw [List.length_append, bytes_len]
  simp

theorem rc_io (rc : ReceiverChain) :
    (BitCodec.encode rc).length + 1 ≤
      768 * (8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) := by
  change (BitCodec.encode rc.senderRatchetKey ++
    (BitCodec.encode rc.chainKey ++ BitCodec.encode rc.messageKeys)).length + 1 ≤ _
  have h1 := opt_le 288 (fun c => (ck_len c).le) rc.chainKey
  have h2 := encodeList_le_sum (fun mk : MessageKeyGenerator => (mk.seed.length + 31) / 32 + 2)
    rc.messageKeys (fun mk _ => by rw [mkg_len]; omega)
  rw [List.length_append, List.length_append, pk_len]
  omega

/-- Encoded length of the SPQR-carrying session record. -/
theorem session_len (s : SessionState (List (BitVec 8))) :
    (BitCodec.encode s).length ≤
      1636 + 768 * (s.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
        s.pqRatchetState.length * 9 + 1 := by
  change (BitCodec.encode s.sessionVersion ++ (BitCodec.encode s.localIdentity ++
    (BitCodec.encode s.remoteIdentity ++ (BitCodec.encode s.rootKey ++
    (BitCodec.encode s.previousCounter ++ (BitCodec.encode s.senderChain ++
    (BitCodec.encode s.receiverChains ++ (BitCodec.encode s.pendingPreKey ++
    BitCodec.encode s.pqRatchetState)))))))).length ≤ _
  have h3 := opt_le 256 (fun k => (idk_len k).le) s.remoteIdentity
  have h6 := opt_le 800 (fun c => (sc_len c).le) s.senderChain
  have h7 := encodeList_le_sum (fun rc : ReceiverChain =>
    8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
    s.receiverChains (fun rc _ => rc_io rc)
  have h8 : (BitCodec.encode s.pendingPreKey).length = 1 := rfl
  simp only [List.length_append, idk_len, bytes_len, h8]
  simp only [BitCodec.encode, List.length_ofFn] at *
  omega

theorem ghostSt_len (g : GhostState (List (BitVec 8))) :
    (BitCodec.encode g).length ≤ 768 * ReductionDsl.ghostStIo g := by
  change (BitCodec.encode g.party ++ (BitCodec.encode g.session ++
    (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))).length ≤ _
  have hs := session_len g.session
  have he := nat_io g.epoch
  have hc := encodeList_le_sum (fun e : Nat => bits e / 256 + 1) g.chainEpochs
    (fun e _ => nat_io e)
  unfold ReductionDsl.ghostStIo
  simp only [List.length_append, party_len]
  omega

theorem binSt_len (bs : BinState) :
    (BitCodec.encode bs).length ≤ 768 * ReductionDsl.binStIo bs := by
  change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++
    (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length ≤ _
  have he := nat_io bs.epochs.epoch
  have hc := encodeList_le_sum (fun p : PublicKey × Nat => 3 + bits p.2 / 256)
    bs.epochs.chains (fun p _ => by
      change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length + 1 ≤ _
      have := nat_io p.2
      rw [List.length_append, pk_len]
      omega)
  unfold ReductionDsl.binStIo
  simp only [List.length_append, party_len, bytes_len]
  omega

/-! ## `LeafIO (atomicSig ℓ Pt)` -/

/-- **Leaf hypothesis for `atomicSig`**: with `instSigCodecAtomic`, every sort encodes in at most
`768 * AtomicSort.io` bits, given a `Pt` codec of at most `768` bits. -/
theorem atomicLeafIO (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) : LeafIO (atomicSig ℓ Pt) where
  len_le b v := by
    cases b with
    | pbytes w =>
      change (BitCodec.encode (α := List UInt8) v).length ≤ 768 * ((v.length + 31) / 32 + 1)
      rw [encodeList_const_length (α := UInt8) 8 (fun b => by simp) v]
      omega
    | bytes w =>
      change (BitCodec.encode (α := List (BitVec 8)) v).length ≤ 768 * ((v.length + 31) / 32 + 1)
      rw [bytes_len]
      omega
    | pu32 => change (BitCodec.encode (α := BitVec 32) v.toBitVec).length ≤ 768 * 1; simp
    | u8 => change (BitCodec.encode (α := BitVec 8) v).length ≤ 768 * 1; simp
    | u32 => change (BitCodec.encode (α := BitVec 32) v).length ≤ 768 * 1; simp
    | u64 => change (BitCodec.encode (α := BitVec 64) v).length ≤ 768 * 1; simp
    | bv128 => change (BitCodec.encode (α := BitVec 128) v).length ≤ 768 * 1; simp
    | bv256 => change (BitCodec.encode (α := BitVec 256) v).length ≤ 768 * 1; simp
    | bv512 => change (BitCodec.encode (α := BitVec 512) v).length ≤ 768 * 2; simp
    | fin n =>
      change (BitCodec.encode (α := Nat) v.val).length ≤ 768 * (bits v.val / 256 + 1)
      have := nat_io v.val
      omega
    | pk => change (BitCodec.encode (α := PublicKey) v).length ≤ 768 * 2; rw [pk_len]; omega
    | idKey =>
      change (BitCodec.encode (α := IdentityKey) v).length ≤ 768 * 2; rw [idk_len]; omega
    | plain =>
      change (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) v).length ≤ 768 * (ℓ / 32 + 1)
      rw [encode_vector_const_length 8 (fun b => by simp)]
      omega
    | pt => change (BitCodec.encode v).length ≤ 768 * 1; have := hPt v; omega
    | ghostSt => exact ghostSt_len v
    | binSt => exact binSt_len v
  pos b v := by
    cases b <;> simp [ReductionDsl.AtomicSort.io, ReductionDsl.ghostStIo,
      ReductionDsl.binStIo] <;> omega

/-- `LeafIO` for the default carrier `Pt = Empty`. -/
theorem atomicLeafIO_empty (ℓ : Nat) : LeafIO (atomicSig ℓ Empty) :=
  atomicLeafIO ℓ Empty (fun p => p.elim)

/-! ## Op shapes -/

/-- Every op type of `O` is table-free with at most `Kn` nodes. -/
@[expose] def OpsShape {S : Sig} (O : Ops S) (Kn : Nat) : Prop :=
  ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl ∧ tyNodes (O.dom o) ≤ Kn ∧ tyNodes (O.cod o) ≤ Kn

theorem OpsShape.mono {S : Sig} {O : Ops S} {K K' : Nat} (h : OpsShape O K) (hK : K ≤ K') :
    OpsShape O K' := fun o =>
  ⟨(h o).1, (h o).2.1, (h o).2.2.1.trans hK, (h o).2.2.2.trans hK⟩

theorem OpsShape.sum {S : Sig} {O₁ O₂ : Ops S} {K : Nat} (h₁ : OpsShape O₁ K)
    (h₂ : OpsShape O₂ K) : OpsShape (Ops.sum O₁ O₂) K
  | .inl o => h₁ o
  | .inr o => h₂ o

theorem OpsShape.noTbl {S : Sig} {O : Ops S} {K : Nat} (h : OpsShape O K) :
    ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl := fun o => ⟨(h o).1, (h o).2.1⟩

theorem OpsShape.nodes {S : Sig} {O : Ops S} {K : Nat} (h : OpsShape O K) :
    ∀ o, tyNodes (O.dom o) ≤ K ∧ tyNodes (O.cod o) ≤ K := fun o => ⟨(h o).2.2.1, (h o).2.2.2⟩

/-- Boolean `Ty.NoTbl`. -/
@[expose] def noTblB {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => noTblB t
  | .prod t u | .sum t u => noTblB t && noTblB u
  | .tbl _ => false

theorem noTbl_of_noTblB {S : Sig} : ∀ (t : Ty S), noTblB t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => noTbl_of_noTblB t h
  | .list t, h => noTbl_of_noTblB t h
  | .prod t u, h => by
      simp only [noTblB, Bool.and_eq_true] at h
      exact ⟨noTbl_of_noTblB t h.1, noTbl_of_noTblB u h.2⟩
  | .sum t u, h => by
      simp only [noTblB, Bool.and_eq_true] at h
      exact ⟨noTbl_of_noTblB t h.1, noTbl_of_noTblB u h.2⟩
  | .tbl _, h => by simp [noTblB] at h

/-- Discharge one op's shape obligation by evaluation (the leaf parameters are never inspected). -/
theorem shape_of {S : Sig} {d c : Ty S} {K : Nat} (h1 : noTblB d = true) (h2 : noTblB c = true)
    (h3 : Nat.ble (tyNodes d) K = true) (h4 : Nat.ble (tyNodes c) K = true) :
    d.NoTbl ∧ c.NoTbl ∧ tyNodes d ≤ K ∧ tyNodes c ≤ K :=
  ⟨noTbl_of_noTblB d h1, noTbl_of_noTblB c h2, Nat.le_of_ble_eq_true h3,
    Nat.le_of_ble_eq_true h4⟩

/-- Boolean form of one op's `OpsShape` obligation. -/
@[expose] def opShapeB {S : Sig} (O : Ops S) (K : Nat) (o : O.Op) : Bool :=
  noTblB (O.dom o) && noTblB (O.cod o) && Nat.ble (tyNodes (O.dom o)) K &&
    Nat.ble (tyNodes (O.cod o)) K

theorem OpsShape.of_opShapeB {S : Sig} {O : Ops S} {K : Nat} (h : ∀ o, opShapeB O K o = true) :
    OpsShape O K := fun o => by
  have := h o
  simp only [opShapeB, Bool.and_eq_true] at this
  exact shape_of this.1.1.1 this.1.1.2 this.1.2 this.2

section Shapes

variable (ℓ : Nat) (Pt : Type)

theorem pureOps_shapeB : ∀ o, opShapeB (ReductionDsl.atomicPureOps ℓ Pt) 54 o = true := by
  intro o; cases o <;> rfl

theorem pureOps_shape : OpsShape (ReductionDsl.atomicPureOps ℓ Pt) 54 :=
  OpsShape.of_opShapeB (pureOps_shapeB ℓ Pt)

/-- `pqAtomicOps = atomicPureOps 0 Empty` over `pqAtomicSig`. -/
theorem pqAtomicOps_shape : OpsShape ReductionDsl.pqAtomicOps 54 := pureOps_shape 0 Empty

end Shapes

/-- **Unconditional** per-op macro time for every `Kn = 54` atomic op table (no `ValFitsW`
premise): `wordMacroSpec_opX_le_any` at the `OpsShape` witness. -/
theorem opX_le_of_shape54_any {S : Sig} [SigCodec S] {O : Ops S} (hsh : OpsShape O 54)
    (w : Nat) (hw : Computational.Proofs.WordRAM.Compile.MacroExt.macroW0 ≤ w)
    (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S) (hL : LeafIO S)
    (idE : O.Op → Nat) (decE : Nat → Option O.Op)
    (hdec : ∀ o, decE (idE o) = some o) (o : O.Op) (x : (O.dom o).denote) :
    Computational.Proofs.WordRAM.Compile.MacroExt.macroOpX
        (Computational.Proofs.WordRAM.Compile.MacroWordSpec.wordMacroSpec w hw hS hL idE decE
          hdec hsh.noTbl o) x ≤ 15581 * (O.honestCost o x + 1) :=
  Computational.Proofs.WordRAM.Compile.MacroWordSpec.wordMacroSpec_opX_le_any w hw hS hL idE decE
    hdec hsh.noTbl 54 hsh.nodes o x

end Computational.Proofs.WordRAM.Compile.MacroWordAtomic
