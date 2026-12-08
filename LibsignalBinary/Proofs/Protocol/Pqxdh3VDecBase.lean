/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.PqxdhAcceptDecomp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `<Pqxdh as Handshake>::accept` VDec Callees, Helpers, & Pre-Decaps Proof (`Pqxdh3VDecBase`)

Callee environment (`pqxdhAcceptCallees` / `pqxdhAcceptCallees_ok`), error-packing and alloca
helpers, and the unified `IRReachesExit` proof of `B0..B40` (entry through pre-decapsulation
validation, error paths, and handover at `B41`) for `GeneratedLean.VDec.PqxdhAcceptDecomp` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pers_dup sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  bupd_mono bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (fpInv recoverXEven edSmul)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Top (runtime_satisfies)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolPqxdhCanonPlacement ProtocolPqxdhCanonCtx
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolPqxdhAcceptCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own RustBoxSliceOwn
  IdentityKeyPairAt IdentityKeyAt KeyPairAt PrivateKeyAt PublicKeyAt KemKeyPairOwn
  SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  publicKeyIsCanonicalAtom publicKeyIsCanonicalPure publicKeyIsCanonicalSpec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeyCalculateAgreementSym CurveAgreementResultOwn
  privateKeyCalculateAgreementSpec private_key_calculate_agreement_sym_ok
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  RustVecU8CapOwn vecAppendElementsAtom vecAppendElementsSpec vec_append_elements_atom_ok
  VecAppendBudgetOk vecAppendCapAfter vecAppendPhysAfter vecAppendSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  publicKeyIsCanonicalSym OptKeyPairAt RecipientParamsOwn pqxdhBobPreDecapsOk pqxdhAcceptEval
  pqxdhDeriveKeys
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (pqxdhAcceptAtom PqxdhAcceptResultOwn dealloc_no_refund_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  cst16_off4d0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
)
open GeneratedLean.VDec.PqxdhAcceptDecomp (
  pqxdhAcceptMachCFG pqxdhAcceptHints pqxdhAcceptIR pqxdhAccept_noVen
)
open VDec.IR (CalleeEnv IRCallSpec IRReachesExit AllocaId Val allocasUninit)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv CalleeEntryOk
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret
)

attribute [local irreducible] fpInv recoverXEven edSmul

/-! ## 1. Parameterized Callee Environment (`pqxdhAcceptCallees` & `pqxdhAcceptCallees_ok`) -/

/-- `CalleeEnv` for `pqxdhAcceptIR`, parameterized by post-decaps entries (`[5]` decaps,
`[8]` `expand_multi_info`, `[9]` `extract`). -/
@[expose] def pqxdhAcceptCallees {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (decapsPred expandPred extractPred : IRCallSpec → Prop) : CalleeEnv :=
  calleeEnvOfList pl pqxdhAcceptMachCFG.symSigs [
    fun s => ∃ pa sa : Nat,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ (ptr : BitVec 64) (req pa sa : Nat),
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey),
      s = abiCallSpec 1 1 (publicKeyIsCanonicalSpec pkPtr dq pk),
    fun s => ∃ (sretPtr skPtr pkPtr : BitVec 64) (dqSk dqPk : Dfrac)
        (sk : PrivateKey) (pk : PublicKey) (pa sa : Nat),
      s = abiCallSpecSret 2 0
        (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa),
    decapsPred,
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    fun _ => False,
    expandPred,
    extractPred,
    fun s => ∃ (selfPtr otherPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
        (bs other : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpec 3 1
        (vecAppendElementsSpec m.Heap m.Block selfPtr otherPtr dq cap bs other pa sa
          (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))),
    fun _ => False, fun _ => False, fun _ => False
  ]

theorem pqxdhAcceptCallees_symAddr_11 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dp ep xp : IRCallSpec → Prop) :
    (pqxdhAcceptCallees pl m dp ep xp).symAddr 11 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id := by
  simp [pqxdhAcceptCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, pqxdhAcceptMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact congrArg pl.atomAddr (by decide)

theorem pqxdhAcceptCallees_symAddr_12 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dp ep xp : IRCallSpec → Prop) :
    (pqxdhAcceptCallees pl m dp ep xp).symAddr 12 = pl.atomAddr cst16_off4d0Atom.id := by
  simp [pqxdhAcceptCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, pqxdhAcceptMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact congrArg pl.atomAddr (by decide)

theorem pqxdhAcceptCallees_symAddr_13 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (dp ep xp : IRCallSpec → Prop) :
    (pqxdhAcceptCallees pl m dp ep xp).symAddr 13 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id := by
  simp [pqxdhAcceptCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, pqxdhAcceptMachCFG,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact congrArg pl.atomAddr (by decide)

theorem pqxdhAcceptCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl)
    (dp ep xp : IRCallSpec → Prop)
    (hpl : ProtocolPlacementCore pl)
    (hplCanon : ProtocolPqxdhCanonPlacement pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hextSupp : ProtocolExtSupplement onExit pl ctx kyberDecaps)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr publicKeyIsCanonicalAtom.id) ctx
        (publicKeyIsCanonicalSpec pkPtr dq pk))
    (hdp : CalleeEntryOk onExit pqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 5 dp pqxdhAcceptMachCFG.sretSyms)
    (hep : CalleeEntryOk onExit pqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 8 ep pqxdhAcceptMachCFG.sretSyms)
    (hxp : CalleeEntryOk onExit pqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs 9 xp pqxdhAcceptMachCFG.sretSyms) :
    CalleeAbiEnv onExit pqxdhAcceptAtom pl ctx (pqxdhAcceptSubStack m)
      pqxdhAcceptMachCFG.symSigs (pqxdhAcceptCallees pl m dp ep xp) pqxdhAcceptMachCFG.sretSyms := by
  have hnv : ∀ {sym},
      ∀ r ∈ pqxdhAcceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt pqxdhAcceptAtom.id r.offset = none :=
    fun {_} => pqxdhAccept_noVen pl (fun off _ => hpl.no_veneers pqxdhAcceptAtom.id off)
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) rfl hnv
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [rdlAllocSpec, pqxdhAcceptSubStack]; omega,
          rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm⟩
  | 1 =>
    cases hget
    exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) rfl hnv
      fun _ ⟨ptr, req, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, pqxdhAcceptSubStack]; omega,
          dealloc_no_refund_ok m ptr req pa sa hpl hrt hm⟩
  | 2 =>
    cases hget
    exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) rfl hnv
      fun _ hs =>
        ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, pqxdhAcceptSubStack]; omega,
          rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt⟩
  | 3 =>
    cases hget
    exact calleeEntryOk_abi (symId := 3) (symName := publicKeyIsCanonicalSym) rfl hnv
      fun _ ⟨pkPtr, dq, pk, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [publicKeyIsCanonicalSpec, pqxdhAcceptSubStack]; omega,
          by rw [show pl.symAddr publicKeyIsCanonicalSym = pl.atomAddr publicKeyIsCanonicalAtom.id
                from hplCanon.sym_22]
             exact hcanon pkPtr dq pk⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4) (symName := privateKeyCalculateAgreementSym) rfl hnv
      fun _ ⟨sretPtr, skPtr, pkPtr, dqSk, dqPk, sk, pk, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [privateKeyCalculateAgreementSpec, pqxdhAcceptSubStack]; omega,
          private_key_calculate_agreement_sym_ok m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa
            hpl (runtime_satisfies hpl.runtime) hextCrypto hcore hro hrt hm
            hextSupp.subtle_black_box_dalek_ok⟩
  | 5 => cases hget; exact hdp
  | 6 =>
    cases hget
    exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") rfl hnv
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, pqxdhAcceptSubStack]; omega,
          AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
            (memcpy_uninit_sym_ok dq src hpl.runtime.sym_memcpy)⟩
  | 7 => cases hget; exact calleeEntryOk_data
  | 8 => cases hget; exact hep
  | 9 => cases hget; exact hxp
  | 10 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 10) (calleeId := vecAppendElementsAtom.id) rfl hnv
      fun _ ⟨selfPtr, otherPtr, dq, cap, bs, other, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp only [vecAppendElementsSpec, pqxdhAcceptSubStack]
            change 48 + (112 + max m.mallocStackNeed (max 64 m.reallocStackNeed)) ≤ _
            omega,
          vec_append_elements_atom_ok m selfPtr otherPtr dq cap bs other pa sa hpl halloc_ctx hcanonCtx hrt hm⟩
  | 11 => cases hget; exact calleeEntryOk_data
  | 12 => cases hget; exact calleeEntryOk_data
  | 13 => cases hget; exact calleeEntryOk_data

/-! ## 2. Pure Helpers & Packing Lemmas -/

theorem uninit_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add h)

theorem uninit_merge (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add h).symm

theorem uninit_merge_off (p : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 (off + m)) n ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) (m + n) := by
  have ha : p + BitVec.ofNat 64 (off + m) = (p + BitVec.ofNat 64 off) + BitVec.ofNat 64 m := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha]; exact Entails.of_eq (ptsToUninit_add h).symm

theorem forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [h] using ptsTo_uninit_of_full p bs

theorem forget_u64 (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 w)

theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hp_lt := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rcases i with _ | i
  · rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (p.toNat + 1) % 2 = 1 := by omega
    simp [h1]
  · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd : (p.toNat + 1) / 2 = p.toNat / 2 := by omega
    simp [hd]

theorem word64_head_byte_eq (b : BitVec 8) (rest : List (BitVec 8)) (h : rest.length = 7) :
    (word64OfBytesLE (b :: rest) 0).truncate 8 = b := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  have hle : leBytes64 (word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b, b1, b2, b3, b4, b5, b6, b7] :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)
  have hh : (leBytes64 (word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0)).head? =
      some ((word64OfBytesLE [b, b1, b2, b3, b4, b5, b6, b7] 0).truncate 8) := by
    simp only [leBytes64, List.head?_cons, Option.some.injEq]
    ext i hi; simp
  rw [hle] at hh
  exact Option.some.inj hh.symm

theorem trunc32_and_ff_of_head3 (rest : List (BitVec 8)) (h : rest.length = 7) :
    (BitVec.truncate 32 (word64OfBytesLE (3#8 :: rest) 0) &&& 255#32) = 3#32 := by
  have hb := word64_head_byte_eq 3#8 rest h
  have hmask : ∀ w : BitVec 64, (BitVec.truncate 32 w &&& 255#32) = BitVec.zeroExtend 32 (BitVec.truncate 8 w) := by
    intro w; bv_solve
  rw [hmask, hb]; rfl

theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 =
      List.replicate 32 0xff#8 := by decide

theorem malloc28_le_pqxdhAcceptNeed :
    mallocPhysCost 28 ≤ pqxdhAcceptPhysNeed ∧ mallocSlotsCost 28 ≤ pqxdhAcceptSlotsNeed := by
  decide

theorem split_dh_err_pad15 (base : BitVec 64) (pad15 : List (BitVec 8)) (hpad15 : pad15.length = 15) :
    ptsTo ((base + 24#64) + 8#64) .full (3#8 :: pad15) ⊢
      ptsToU64 (base + 32#64) .full (word64OfBytesLE (3#8 :: pad15.take 7) 0) ∗
      ptsToU64 (base + 40#64) .full (word64OfBytesLE (pad15.drop 7) 0) := by
  have h1 : 3#8 :: pad15 = (3#8 :: pad15.take 7) ++ pad15.drop 7 := by
    rw [List.cons_append, List.take_append_drop]
  have hlen1 : (3#8 :: pad15.take 7).length = 8 := by simp [hpad15]
  have hlen2 : (pad15.drop 7).length = 8 := by simp [hpad15]
  have hw1 : leBytes64 (word64OfBytesLE (3#8 :: pad15.take 7) 0) = 3#8 :: pad15.take 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have hw2 : leBytes64 (word64OfBytesLE (pad15.drop 7) 0) = pad15.drop 7 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  conv_lhs =>
    rw [h1, show (base + 24#64) + 8#64 = base + 32#64 by bv_omega,
        ptsTo_append (bs1 := 3#8 :: pad15.take 7) (by omega), hlen1,
        show (base + 32#64) + 8#64 = base + 40#64 by bv_omega]
  unfold ptsToU64; rw [hw1, hw2]; exact Entails.rfl

theorem pqxdhAcceptEval_ne_err_of_preDecapsOk (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair)
    (hpre : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (err : SignalProtocolError) :
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp ≠ .error err := by
  unfold pqxdhBobPreDecapsOk at hpre
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hpre
  rcases hpre with ⟨⟨⟨⟨⟨⟨hcan, h1⟩, h2⟩, h3⟩, h4⟩, hhead⟩, hlen⟩
  have h1f := beq_eq_false_iff_ne.mpr h1
  have h2f := beq_eq_false_iff_ne.mpr h2
  have h3f := beq_eq_false_iff_ne.mpr h3
  unfold pqxdhAcceptEval; dsimp only
  rw [hcan, h1f, h2f, h3f]
  cases ctBs with
  | nil => simp at hhead
  | cons b0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases ourOpkKp with
    | none => simp [hlen]
    | some opk =>
      simp only [bne_iff_ne, ne_eq] at h4
      have h4f := beq_eq_false_iff_ne.mpr h4
      dsimp only; rw [h4f]; simp [hlen]

theorem pack_pqxdh_copy_err (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tag : Nat) (w0 w1 : BitVec 64)
    (pad4 mid32 tail48 : List (BitVec 8)) (err : SignalProtocolError)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) (hmid32 : mid32.length = 32) (htail48 : tail48.length = 48)
    (hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : isSpeCopyTag tag = true)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne23 : tag ≠ 23) :
    (ptsToU32 sretPtr .full 1#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full w0 ∗
      ptsToU64 (sretPtr + 16#64) .full w1 ∗
      ptsTo (sretPtr + 24#64) .full mid32 ∗
      ptsTo (sretPtr + 56#64) .full tail48) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.error err) := by
  subst hw0
  dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ tail48)
  rw [pure_eq_emp ⟨hsret104, hpad4, htail48⟩, emp_sepConj]
  have hspe :
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsToU64 (sretPtr + 16#64) .full w1 ∗
        ptsTo (sretPtr + 24#64) .full mid32) ⊢
      ∃ₛ rv : SpeRuntimeVal,
        ⌜SpeMatchesModel rv err⌝ ∗
        SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv := by
    refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w1 ++ mid32)))
    have hnv23 : ∀ pl40, SpeRuntimeVal.copy tag (leBytes64 w1 ++ mid32) ≠ .copy 23 pl40 := by
      intro pl40 heq; cases heq; exact hne23 rfl
    dsimp only [SignalProtocolErrorValOwn, ptsToU64]
    rw [pure_eq_emp (hmatch _ hnv23), emp_sepConj,
        pure_eq_emp ⟨by bv_omega, hcopy, by simp [hmid32]⟩, emp_sepConj,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 16#64) (bs1 := leBytes64 w1) (bs2 := mid32) (by simp [hmid32]),
        show (leBytes64 w1).length = 8 by simp,
        show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega]
    sep_frame
  rw [show sretPtr + 56#64 = sretPtr + 0x38#64 from rfl]
  sep_rw [hspe]; sep_frame

theorem split_sret104_copy_err (p : BitVec 64) :
    ptsToUninit p 104 ⊢
      ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 16 ∗
        ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 48 := by
  rw [ptsToUninit_add (addr := p) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := p + 4#64) (m := 4) (n := 96) (by decide),
      ptsToUninit_add (addr := p + 4#64 + 4#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := p + 4#64 + 4#64 + 16#64) (m := 32) (n := 48) (by decide)]
  have h1 : p + 4#64 + 4#64 = p + 8#64 := by bv_omega
  have h2 : p + 8#64 + 16#64 = p + 24#64 := by bv_omega
  have h3 : p + 24#64 + 32#64 = p + 56#64 := by bv_omega
  rw [h1, h2, h3]; sep_perm

theorem split_sret104_ct_err (p : BitVec 64) :
    ptsToUninit p 104 ⊢
      ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 16 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 24 ∗ ptsToUninit (p + 56#64) 48 := by
  refine Entails.trans (split_sret104_copy_err p) ?_
  rw [ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 24) (by decide),
      show p + 24#64 + 8#64 = p + 32#64 by bv_omega]
  sep_perm

theorem split_sret104_not_can (p : BitVec 64) :
    ptsToUninit p 104 ⊢
      ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 16 ∗
        ptsToUninit (p + 24#64) 16 ∗ ptsToUninit (p + 40#64) 1 ∗
        ptsToUninit (p + 41#64) 15 ∗ ptsToUninit (p + 56#64) 48 := by
  refine Entails.trans (split_sret104_copy_err p) ?_
  rw [ptsToUninit_add (addr := p + 24#64) (m := 16) (n := 16) (by decide),
      show p + 24#64 + 16#64 = p + 40#64 by bv_omega,
      ptsToUninit_add (addr := p + 40#64) (m := 1) (n := 15) (by decide),
      show p + 40#64 + 1#64 = p + 41#64 by bv_omega]
  sep_perm

theorem intro_ro_invalidBaseKey {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl) (hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id).toNat + 28 ≤ 2 ^ 64 ∧
        (pl.atomAddr cst16_off4d0Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ∗
        ptsTo (pl.atomAddr cst16_off4d0Atom.id) .discarded cst16_off4d0Atom.bytes) := by
  let a1 := lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom
  let a2 := cst16_off4d0Atom
  have hro1 : ctx ⊢ RODataAtomLoaded a1 pl :=
    Entails.trans hacc (by unfold ProtocolPqxdhAcceptCtx; sep_cancel)
  have hro2 : ctx ⊢ RODataAtomLoaded a2 pl :=
    Entails.trans hcanonCtx (by unfold ProtocolPqxdhCanonCtx; sep_cancel)
  have hb1 : RODataAtomLoaded a1 pl ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a1.id) .discarded a1.bytes := by
    have hp1 : RODataAtomLoaded a1 pl ⊢ ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a1 pl)
        (by rw [← AtomSep.sepConj_emp ⌜_⌝]
            exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
              rw [pure_eq_emp (by have : a1.size = 28 := rfl; omega)]; exact Entails.rfl)
    exact Entails.trans (AtomSep.assert_pure_left hp1)
      (sepConj_mono_right _ (roDataAtomLoaded_noRelocs (atom := a1) (pl := pl) rfl rfl))
  have hb2 : RODataAtomLoaded a2 pl ⊢
      ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes := by
    have hp2 : RODataAtomLoaded a2 pl ⊢ ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ :=
      Entails.trans (roDataAtomLoaded_bounds a2 pl)
        (by rw [← AtomSep.sepConj_emp ⌜_⌝]
            exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
              rw [pure_eq_emp (by have : a2.size = 16 := rfl; omega)]; exact Entails.rfl)
    exact Entails.trans (AtomSep.assert_pure_left hp2)
      (sepConj_mono_right _ (roDataAtomLoaded_noRelocs (atom := a2) (pl := pl) rfl rfl))
  have h12 : ctx ⊢ (⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes) ∗
      (⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (AtomSep.sepConj_mono (Entails.trans hro1 hb1) (Entails.trans hro2 hb2))
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans h12 ?_))
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜(pl.atomAddr a1.id).toNat + 28 ≤ 2 ^ 64⌝ ∗ ⌜(pl.atomAddr a2.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr a1.id) .discarded a1.bytes ∗ ptsTo (pl.atomAddr a2.id) .discarded a2.bytes) ?_
  refine pure_sepConj_elim_left fun hp1 => pure_sepConj_elim_left fun hp2 => ?_
  exact pure_sepConj_intro_left ⟨hp1, hp2⟩ Entails.rfl

/-! ## 3. Shared Environment (`PqxdhVDecEnv`) & Error / Exit Blocks -/

structure PqxdhVDecEnv (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (dp ep xp : IRCallSpec → Prop)
    (post tailPost : List Val → SepProp)
    (exitHook : Nat → List Val → SepProp → Prop) where
  ab : AllocaId → BitVec 64
  hab_bnd : (ab 0).toNat + 4856 ≤ Arm64.USER_VA_LIMIT
  hab_mod16 : (ab 0).toNat % 16 = 8
  sretPtr : BitVec 64
  paramsPtr : BitVec 64
  ctBoxPtr : BitVec 64
  dqP : Dfrac
  dqCt : Dfrac
  ourIk : IdentityKey
  ourIdSk : PrivateKey
  ourSpkKp : KeyPair
  theirIk : IdentityKey
  theirEk : PublicKey
  kpkPub : List (BitVec 8)
  kpkSec : List (BitVec 8)
  ctBs : List (BitVec 8)
  ourOpkKp : Option KeyPair
  selfSess : Bool
  physAvail : Nat
  slotsAvail : Nat
  hsretAl : sretPtr.toNat % 8 = 0
  hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64
  hpa0 : pqxdhAcceptPhysNeed ≤ physAvail
  hsa0 : pqxdhAcceptSlotsNeed ≤ slotsAvail
  hacc : ctx ⊢ ProtocolPqxdhAcceptCtx pl
  hcanonCtx : ctx ⊢ ProtocolPqxdhCanonCtx pl
  hret_err : ∀ (err : SignalProtocolError) (pa sa : Nat),
    pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .error err →
    physAvail - pqxdhAcceptPhysNeed ≤ pa → slotsAvail - pqxdhAcceptSlotsNeed ≤ sa →
    (ctx ∗ PqxdhAcceptResultOwn m.Block sretPtr .full (.error err) ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      m.Heap pa sa) ⊢ tailPost []
  hpost_of_tail : (tailPost [] ∗ ptsToUninit (ab 0) 4856) ⊢ post []

section PqxdhVDec

variable {F : ShaCompress}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {dp ep xp : IRCallSpec → Prop}
  {post tailPost : List Val → SepProp}
  {exitHook : Nat → List Val → SepProp → Prop}

theorem PqxdhVDecEnv.ab0_bnd
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    (off len : Nat) (h : off + len ≤ 4856) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 := e.hab_bnd
  have h2 : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  bv_omega

/-- Shorthand `IRReachesExit` over `pqxdhAcceptIR` and `pqxdhAcceptCallees`. -/
abbrev PqxdhReaches
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    (bid : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReachesExit pqxdhAcceptIR (pqxdhAcceptCallees pl m dp ep xp) e.ab post tailPost exitHook
    bid args P

/-- `B59 [secBuf, 192] → B60`: deallocate the 192-byte secret buffer and return. -/
theorem pqxdh_b59_dealloc_ret
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64)
    (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhReaches e 59 [.i64 secBuf, .i64 192#64]
      (ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (freeBlockNoRefundSpec m.Heap m.Block secBuf 192 pa sa m.freeStackNeed)
  · ir_steps; ir_enter; ir_ret
    · sep_rw [hret]; exact Entails.trans (by sep_perm) e.hpost_of_tail

/-- `B58 [192] → B59 → B60`: load `secBuf` from `ab 0 + 8`, reclaim `ab 0`, dealloc 192 B, return. -/
theorem pqxdh_b58_dealloc_ret
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {pa sa : Nat} {R : SepProp}
    (hsecNe : secBuf ≠ 0#64)
    (hret : (R ∗ m.Heap pa sa) ⊢ tailPost []) :
    PqxdhReaches e 58 [.i64 192#64]
      (ptsToUninit (e.ab 0) 8 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ R) := by
  ir_enter; ir_steps
  ir_sep_apply (forget_u64 (e.ab 0 + 8#64) secBuf)
  ir_sep_apply (uninit_merge (e.ab 0) 8 8 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 16 4840 (by decide))
  exact IRReachesExit.conseq (by sep_frame) (pqxdh_b59_dealloc_ret e hsecNe hret)

/-- `B15 [dhErrWord, sretPtr, w2]` (`dh1..3 == 0` error): takes `B15 → B19 → B24 → B58 → B59 → B60`. -/
theorem pqxdh_b15_dh_err
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhReaches e 15 [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 e.sretPtr, .i64 w2]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter
      ir_sep_apply (split_sret104_copy_err e.sretPtr)
      ir_steps
      ir_branch hnz
      · ir_sep_apply (forget_u64 (e.ab 0) 192#64)
        ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
        ir_materialize_uninit (e.sretPtr + 24#64), mid32, hmid32
        ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
        have hw0 : ((8 : BitVec 64) &&& 0xffffffffffff ||| 0x8000000000000000 ||| 2) =
            speTagBaseWord + 10#64 := by decide
        have hw1 : ((0 : BitVec 64) &&& 255) = 0#64 := by decide
        have haddr16 : (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) = e.sretPtr + 16#64 := by bv_omega
        rw [hw0, hw1, haddr16]
        have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10
          (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48 .invalidKeyAgreement
          e.hsret104 hpad4 hmid32 htail48 rfl (by decide) (fun _ h => h) (by decide)
        ir_sep_apply hpack
        exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_b58_dealloc_ret e
            (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement) ∗
              RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
                e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
            hsecNe (by
              refine Entails.trans (by sep_perm) (e.hret_err .invalidKeyAgreement pa sa heval hpa hsa)))
      · exfalso; simp at hnz
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B32 [dhErrWord, w2, sretPtr]` (`dh4 == 0` error): takes `B32 → B49 → B53 → B54 → B58 → B59 → B60`. -/
theorem pqxdh_b32_dh4_err
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf w2 : BitVec 64} {pa sa : Nat} {p7 : List (BitVec 8)}
    (hp7 : p7.length = 7) (hsecNe : secBuf ≠ 0#64)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error .invalidKeyAgreement)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhReaches e 32 [.i64 (word64OfBytesLE (3#8 :: p7) 0), .i64 w2, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  rw [trunc32_and_ff_of_head3 p7 hp7]
  ir_branch hgt
  · ir_enter
    ir_branch hne
    · ir_enter; ir_enter
      ir_sep_apply (split_sret104_copy_err e.sretPtr)
      ir_steps
      ir_branch hnz
      · ir_sep_apply (forget_u64 (e.ab 0) 192#64)
        ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
        ir_materialize_uninit (e.sretPtr + 24#64), mid32, hmid32
        ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
        have hw0 : ((8 : BitVec 64) &&& 0xffffffffffff ||| 0x8000000000000000 ||| 2) =
            speTagBaseWord + 10#64 := by decide
        have hw1 : ((0 : BitVec 64) &&& 255) = 0#64 := by decide
        have haddr16 : (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) = e.sretPtr + 16#64 := by bv_omega
        rw [hw0, hw1, haddr16]
        have hpack := pack_pqxdh_copy_err m.Block e.sretPtr 10
          (speTagBaseWord + 10#64) 0#64 pad4 mid32 tail48 .invalidKeyAgreement
          e.hsret104 hpad4 hmid32 htail48 rfl (by decide) (fun _ h => h) (by decide)
        ir_sep_apply hpack
        exact IRReachesExit.conseq (by sep_frame)
          (pqxdh_b58_dealloc_ret e
            (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error .invalidKeyAgreement) ∗
              RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
                e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
              RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
            hsecNe (by
              refine Entails.trans (by sep_perm) (e.hret_err .invalidKeyAgreement pa sa heval hpa hsa)))
      · exfalso; simp at hnz
    · exfalso; revert hne; decide
  · exfalso; revert hgt; decide

/-- `B57 [sretPtr, tagWord, payloadWord]` (ciphertext header error): writes `SignalProtocolError`
and jumps to `B58 → B59 → B60`. -/
theorem pqxdh_b57_ct_err
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf w1 : BitVec 64} {tag pa sa : Nat} {err : SignalProtocolError}
    (hsecNe : secBuf ≠ 0#64)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error err)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hmatch : ∀ rv : SpeRuntimeVal, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hpa : e.physAvail - pqxdhAcceptPhysNeed ≤ pa) (hsa : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa) :
    PqxdhReaches e 57 [.i64 e.sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 w1]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToUninit (e.ab 0 + 16#64) 4840 ∗
        ptsToUninit e.sretPtr 104 ∗ ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap pa sa) := by
  ir_enter
  ir_sep_apply (split_sret104_ct_err e.sretPtr)
  ir_steps
  ir_branch hze
  · exfalso; simp at hze
  · ir_sep_apply (forget_u64 (e.ab 0) 192#64)
    ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
    ir_materialize_uninit (e.sretPtr + 32#64), mid24, hmid24
    ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
    have haddr16 : (e.sretPtr + (8 : BitVec 64)) + (8 : BitVec 64) = e.sretPtr + 16#64 := by bv_omega
    have hmerge32 :
        (ptsToU64 (e.sretPtr + 24#64) .full 1568#64 ∗ ptsTo (e.sretPtr + 32#64) .full mid24) =
        ptsTo (e.sretPtr + 24#64) .full (leBytes64 1568#64 ++ mid24) := by
      unfold ptsToU64
      rw [ptsTo_append (addr := e.sretPtr + 24#64) (bs1 := leBytes64 1568#64) (bs2 := mid24)
            (by simp [hmid24]),
          show (leBytes64 1568#64).length = 8 by simp,
          show (e.sretPtr + 24#64) + 8#64 = e.sretPtr + 32#64 by bv_omega]
    have hpack := pack_pqxdh_copy_err m.Block e.sretPtr tag
      (speTagBaseWord + BitVec.ofNat 64 tag) w1 pad4 (leBytes64 1568#64 ++ mid24) tail48
      err e.hsret104 hpad4 (by simp [hmid24]) htail48 rfl hcopy hmatch hne23
    rw [haddr16]; ir_sep_rw [hmerge32]
    ir_sep_apply hpack
    exact IRReachesExit.conseq (by sep_frame)
      (pqxdh_b58_dealloc_ret e
        (R := ctx ∗ PqxdhAcceptResultOwn m.Block e.sretPtr .full (.error err) ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs)
        hsecNe (by
          refine Entails.trans (by sep_perm) (e.hret_err err pa sa heval hpa hsa)))

/-- `B6 [sretPtr] → B7 → B60`: `theirEk` not canonical (`invalidMessage .preKey .decryptionFailed`). -/
theorem pqxdh_b6_not_canonical
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    (heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      .error (.invalidMessage .preKey .decryptionFailed)) :
    PqxdhReaches e 6 [.i64 e.sretPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗ m.Heap e.physAvail e.slotsAvail) := by
  ir_enter
  ir_call rustNoAllocShimSpec
  ir_steps
  have h28_le := malloc28_le_pqxdhAcceptNeed
  ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail m.mallocStackNeed) with buf28
  · ir_pure_left ⟨hbufNe, _, _, hbufBnd⟩
    ir_steps
    ir_branch hoom
    · exfalso; simp [hbufNe] at hoom
    · ir_enter
      ir_sep_apply (intro_ro_invalidBaseKey e.hacc e.hcanonCtx)
      ir_pure_left ⟨hro1Bnd, hro2Bnd⟩
      rw [pqxdhAcceptCallees_symAddr_11]
      ir_sep_apply (split_sret104_not_can e.sretPtr)
      have hro1_28 : lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.length = 28 := by decide
      have hro1_sp1 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ⊢
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
            (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id + 12#64) .discarded
            (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 12) := by
        have hdup := AtomSep.pers_dup
          (ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
            lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes)
        have hs1 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
            lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ⊢
            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
              (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 16) := by
          conv_lhs => rw [← List.take_append_drop 16 lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes]
          rw [ptsTo_append (by simp [hro1_28])]; exact AtomSep.sepConj_elim_left _ _
        have hs2 : ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id) .discarded
            lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes ⊢
            ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.id + 12#64) .discarded
              (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 12) := by
          conv_lhs => rw [← List.take_append_drop 12 lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes]
          rw [ptsTo_append (by simp [hro1_28]), show (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 12).length = 12 by simp [hro1_28]]
          exact AtomSep.sepConj_elim_right _ _
        exact Entails.trans (Entails.of_eq hdup) (sepConj_mono hs1 hs2)
      ir_sep_apply hro1_sp1
      ir_sep_apply (uninit_split buf28 16 12 (by decide))
      ir_steps
      rw [pqxdhAcceptCallees_symAddr_12]
      ir_steps
      set w0 := word128OfBytesLE (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.take 16) 0
      set w1 := word128OfBytesLE (lanon_c518ed943afc4d1f65a73b0e5cb56628_400Atom.bytes.drop 12) 0
      ir_materialize_uninit (e.sretPtr + 4#64), pad4, hpad4
      ir_materialize_uninit (e.sretPtr + 41#64), tail15, htail15
      ir_materialize_uninit (e.sretPtr + 56#64), tail48, htail48
      ir_enter
      ir_ret
      · set strBs := (leBytes128 w0).take 12 ++ leBytes128 w1
        have hstr28 : strBs.length = 28 := by
          dsimp only [strBs]
          rw [List.length_append, List.length_take, AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]
          decide
        have hcst4d0 : leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0) =
            leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64 := by decide
        have hmerge28 :
            ptsTo buf28 .full ((leBytes128 w0).take 12) ∗ ptsTo (buf28 + 12#64) .full (leBytes128 w1) ⊢
              ptsTo buf28 .full strBs := by
          dsimp only [strBs]
          have hl12 : ((leBytes128 w0).take 12).length = 12 := by
            rw [List.length_take, AtomSep.Pure.leBytes128_length]; decide
          rw [ptsTo_append (addr := buf28) (bs1 := (leBytes128 w0).take 12) (bs2 := leBytes128 w1)
                (by rw [hl12, AtomSep.Pure.leBytes128_length]; decide), hl12]
          exact Entails.rfl
        have hpack :
            (ptsToU32 e.sretPtr .full 1#32 ∗
              ptsTo (e.sretPtr + 4#64) .full pad4 ∗
              ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE cst16_off4d0Atom.bytes 0)) ∗
              ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
              ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
              ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
              ptsTo (e.sretPtr + 41#64) .full tail15 ∗
              ptsTo (e.sretPtr + 56#64) .full tail48 ∗
              ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
            PqxdhAcceptResultOwn m.Block e.sretPtr .full
              (.error (.invalidMessage .preKey .decryptionFailed)) := by
          rw [hcst4d0]
          dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          refine Entails.trans ?_ (sepExists_intro _ tail48)
          rw [pure_eq_emp ⟨e.hsret104, hpad4, htail48⟩, emp_sepConj]
          have hspe :
              (ptsTo (e.sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 28#64) ∗
                ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                ptsToU8 (e.sretPtr + 40#64) .full 3#8 ∗
                ptsTo (e.sretPtr + 41#64) .full tail15 ∗
                ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
              ∃ₛ rv : SpeRuntimeVal,
                ⌜SpeMatchesModel rv (.invalidMessage .preKey .decryptionFailed)⌝ ∗
                SignalProtocolErrorValOwn m.Block (e.sretPtr + 8#64) .full rv := by
            refine Entails.trans ?_ (sepExists_intro _ (.withString 24 strBs (3#8 :: tail15)))
            dsimp only [SignalProtocolErrorValOwn, SpeMatchesModel]
            rw [pure_eq_emp (⟨strBs, tail15, htail15, rfl⟩ :
                  ∃ strBytes tail15_1, tail15_1.length = 15 ∧
                    SpeRuntimeVal.withString 24 strBs (3#8 :: tail15) =
                      SpeRuntimeVal.withString 24 strBytes (DefsLayout.messageTypeByte .preKey :: tail15_1)),
                emp_sepConj,
                pure_eq_emp ⟨by have := e.hsret104; bv_omega, by decide, by simp [htail15]⟩, emp_sepConj]
            have hvec :
                (ptsToU64 (e.sretPtr + 16#64) .full 28#64 ∗
                  ptsToU64 (e.sretPtr + 24#64) .full buf28 ∗
                  ptsToU64 (e.sretPtr + 32#64) .full 28#64 ∗
                  ptsTo buf28 .full strBs ∗ m.Block buf28 28) ⊢
                RustVecU8Own m.Block (e.sretPtr + 16#64) .full strBs := by
              dsimp only [RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro _ 28)
              refine Entails.trans ?_ (sepExists_intro _ buf28)
              simp only [hstr28, show ¬(28 = 0) by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero,
                BitVec.add_assoc, BitVec.reduceAdd]
              rw [pure_eq_emp ⟨by have := e.hsret104; bv_omega, Nat.le_refl 28, by decide, hbufNe, hbufBnd⟩, emp_sepConj]
              sep_perm
            rw [ptsTo_append (addr := e.sretPtr + 8#64) (bs1 := leBytes64 _) (bs2 := leBytes64 28#64) (by simp),
                show (leBytes64 (speTagBaseWord + 24#64)).length = 8 by simp,
                show (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 16#64 by bv_omega,
                show (3#8 :: tail15) = [3#8] ++ tail15 from rfl,
                ptsTo_append (addr := (e.sretPtr + 8#64) + 32#64) (bs1 := [3#8]) (bs2 := tail15) (by simp [htail15]),
                show ([3#8] : List (BitVec 8)).length = 1 from rfl,
                show (e.sretPtr + 8#64) + 32#64 = e.sretPtr + 40#64 by bv_omega,
                show (e.sretPtr + 40#64) + 1#64 = e.sretPtr + 41#64 by bv_omega]
            change (ptsToU64 (e.sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
                ptsToU64 (e.sretPtr + 16#64) .full 28#64) ∗ _ ⊢ _
            sep_rw [hvec]; sep_frame
          rw [show e.sretPtr + 56#64 = e.sretPtr + 0x38#64 from rfl]
          sep_rw [hspe]; sep_frame
        sep_rw [hmerge28]; sep_rw [hpack]
        have hres := e.hret_err (.invalidMessage .preKey .decryptionFailed)
          (e.physAvail - mallocPhysCost 28) (e.slotsAvail - mallocSlotsCost 28)
          heval (by omega) (by omega)
        sep_rw [hres]
        refine Entails.trans (by sep_perm : _ ⊢ (tailPost [] ∗ ptsToUninit (e.ab 0) 4856) ∗ _)
          (Entails.trans (AtomSep.sepConj_elim_left _ _) e.hpost_of_tail)
  · exact ⟨by decide, by decide, by decide, by decide,
      Nat.le_trans h28_le.1 e.hpa0, Nat.le_trans h28_le.2 e.hsa0⟩

/-! ## 4. Ciphertext Header Validation (`B37..B40 → B41`) & Full Pre-Decaps (`B0..B40 → B41`) -/

/-- `B37..B40`: validates `ctBs` header (`b0 = 8#8`, `length = 1569`) and `kpkSec.length = 3168`,
handing off to `hb41` at `B41` or returning via `B47`/`B48`/`B51` → `B57`. -/
theorem pqxdh_b37_ct_stage
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    {secBuf : BitVec 64} {secPre : List (BitVec 8)} {pa sa : Nat}
    (hsecNe : secBuf ≠ 0#64) (_hsecBnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hcan : publicKeyIsCanonicalPure e.theirEk = true)
    (hdh1z : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hdh2z : ((x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false)
    (hdh3z : ((x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ==
        List.replicate 32 0#8) = false)
    (hsecPre : match e.ourOpkKp with
      | none =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
          (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ∧
        secPre.length = 128
      | some opk =>
        secPre = List.replicate 32 0xff#8 ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
          (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
          (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ++
          (x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList ∧
        secPre.length = 160 ∧
        ((x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList == List.replicate 32 0#8) = false)
    (hpa_32 : mallocPhysCost 32 ≤ pa) (hsa_32 : mallocSlotsCost 32 ≤ sa)
    (hpa_end : e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32)
    (hsa_end : e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32)
    (hb41 : ∀ (ctPtr : BitVec 64) (ctRest : List (BitVec 8)),
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      pqxdhBobPreDecapsOk e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
      PqxdhReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗
          ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗ ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗ (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    PqxdhReaches e 37 [.i64 e.paramsPtr, .i64 e.sretPtr]
      (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
        ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
        ptsToUninit (e.ab 0 + 24#64) 4832 ∗
        ptsToUninit e.sretPtr 104 ∗
        ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
        m.Block secBuf 192 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap pa sa) := by
  have hsecPre_le : secPre.length ≤ 192 := by
    cases h : e.ourOpkKp <;> rw [h] at hsecPre <;> omega
  have hforget_sec :
      (ptsTo secBuf .full secPre ∗
        ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length)) ⊢
      |==> ptsToUninit secBuf 192 := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full secBuf secPre)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hm := uninit_merge secBuf secPre.length (192 - secPre.length) (by omega)
    simpa [Nat.add_sub_of_le hsecPre_le] using hm
  have heval_ct :
      pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
      (match e.ctBs with
        | [] => .error .noKeyTypeIdentifier
        | b0 :: ctRest =>
          if b0 != 8#8 then .error (.badKeyType b0)
          else if e.ctBs.length != 1569 then .error (.badKeyLength e.ctBs.length)
          else .ok (pqxdhDeriveKeys F (secPre ++ kyberDecaps e.kpkSec ctRest))) := by
    unfold pqxdhAcceptEval; dsimp only
    rw [hcan, hdh1z, hdh2z, hdh3z]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : e.ourOpkKp with
    | none =>
      rw [h] at hsecPre; dsimp only at hsecPre
      cases e.ctBs <;> simp [hsecPre.1, List.append_assoc]
    | some opk =>
      rw [h] at hsecPre; dsimp only at hsecPre ⊢; rw [hsecPre.2.2]
      cases e.ctBs <;> simp [hsecPre.1, List.append_assoc]
  ir_enter
  dsimp only [RecipientParamsOwn, RustBoxSliceOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  ir_exists ctPtr; ir_pure_left ⟨hctBox16, hctLt63, hctNe, hctBnd⟩
  ir_steps
  have hrepackPar :
      (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess := by
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
  cases hct : e.ctBs with
  | nil =>
    ir_branch hlen0
    · ir_enter
      ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
      ir_sep_apply hforget_sec
      ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
      ir_sep_apply hrepackPar
      ir_sep_apply (show (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗ ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 0#64) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs by
        rw [hct]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [List.length_nil, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hctBox16, by decide, hctNe, by rw [hct] at hctBnd; exact hctBnd⟩ (by sep_frame))
      have heval_nil : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
          .error .noKeyTypeIdentifier := by rw [heval_ct, hct]
      have htag7 : (9223372036854775815#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
      rw [htag7]
      exact IRReachesExit.conseq (by sep_frame)
        (pqxdh_b57_ct_err e hsecNe heval_nil (by decide) (by decide) (fun _ h => h)
          (by omega) (by omega))
    · exfalso; simp at hlen0
  | cons b0 ctRest =>
    have hct_nz : (b0 :: ctRest).length ≠ 0 := by simp
    have hct_lt64 : (b0 :: ctRest).length < 2 ^ 64 := by rw [hct] at hctLt63; omega
    ir_branch hlen0
    · exfalso
      simp only [beq_iff_eq] at hlen0
      have ht := congrArg BitVec.toNat hlen0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht; simp at ht
    · simp only [hct_nz, ↓reduceIte]
      have hsplit_b0 : ptsTo ctPtr e.dqCt (b0 :: ctRest) =
          (ptsToU8 ctPtr e.dqCt b0 ∗ ptsTo (ctPtr + 1#64) e.dqCt ctRest) := by
        have h := ptsTo_append (addr := ctPtr) (dq := e.dqCt) (bs1 := [b0]) (bs2 := ctRest)
          (by rw [hct] at hctBnd; simp only [List.length_cons, List.length_nil] at hctBnd ⊢; omega)
        simpa [ptsToU8] using h
      have hrepackCt :
          (ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗
            ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt (BitVec.ofNat 64 (b0 :: ctRest).length) ∗
            ptsTo ctPtr e.dqCt (b0 :: ctRest) ∗
            (if e.dqCt = .full then m.Block ctPtr (b0 :: ctRest).length else emp)) ⊢
          RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs := by
        rw [hct]; dsimp only [RustBoxSliceOwn]
        refine Entails.trans ?_ (sepExists_intro _ ctPtr)
        simp only [hct_nz, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hctBox16, by rw [hct] at hctLt63; exact hctLt63, hctNe, by rw [hct] at hctBnd; exact hctBnd⟩ (by sep_frame)
      ir_enter; ir_sep_rw [hsplit_b0]; ir_steps
      by_cases hb0 : b0 = 8#8
      · subst hb0
        ir_branch hne8
        · exfalso; revert hne8; decide
        · ir_enter
          by_cases hlen1569 : (8#8 :: ctRest).length = 1569
          · have hlen_bv : BitVec.ofNat 64 (8#8 :: ctRest).length = 0x621#64 := by rw [hlen1569]
            rw [hlen_bv]
            ir_branch hne1569
            · exfalso; revert hne1569; decide
            · ir_enter
              have hopen_kem : KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ⊢
                  ⌜(e.paramsPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 ∧ e.kpkPub.length = 1568 ∧ e.kpkSec.length = 3168⌝ ∗
                  RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
                  (∃ₛ kpkSecPtr : BitVec 64,
                    ⌜(e.paramsPtr + 208#64).toNat + 16 ≤ 2 ^ 64 ∧ e.kpkSec.length < 2 ^ 63 ∧
                      kpkSecPtr ≠ 0#64 ∧ kpkSecPtr.toNat + e.kpkSec.length ≤ 2 ^ 64⌝ ∗
                    ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecPtr ∗
                    ptsToU64 (e.paramsPtr + 216#64) e.dqP (BitVec.ofNat 64 e.kpkSec.length) ∗
                    (if e.kpkSec.length = 0 then emp else
                      ptsTo kpkSecPtr e.dqP e.kpkSec ∗ if e.dqP = .full then m.Block kpkSecPtr e.kpkSec.length else emp)) := by
                dsimp only [KemKeyPairOwn, RustBoxSliceOwn]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                exact Entails.rfl
              ir_sep_apply hopen_kem
              ir_pure_left ⟨hkem, hkpkPub, hkpkSec⟩
              ir_exists kpkSecPtr; ir_pure_left ⟨hkSecBox, hkSecLt63, hkSecNe, hkSecBnd⟩
              simp only [hkpkSec]
              ir_steps
              ir_branch hne3168
              · exfalso; revert hne3168; decide
              · have hpreOk : pqxdhBobPreDecapsOk e.ourIk e.ourIdSk e.ourSpkKp
                    e.theirIk e.theirEk e.ctBs e.ourOpkKp = true := by
                  unfold pqxdhBobPreDecapsOk
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
                  refine ⟨⟨⟨⟨⟨⟨hcan, beq_eq_false_iff_ne.mp hdh1z⟩,
                    beq_eq_false_iff_ne.mp hdh2z⟩, beq_eq_false_iff_ne.mp hdh3z⟩, ?_⟩, ?_⟩, ?_⟩
                  · cases h : e.ourOpkKp with
                    | none => rfl
                    | some opk => rw [h] at hsecPre; dsimp only; exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hsecPre.2.2)
                  · rw [hct]; rfl
                  · rw [hct]; exact hlen1569
                have hctRestLen : ctRest.length = 1568 := by simp only [List.length_cons] at hlen1569; omega
                ir_sep_rw [← hsplit_b0]
                ir_sep_apply (show (ptsToU64 (e.paramsPtr + 208#64) e.dqP kpkSecPtr ∗
                    ptsToU64 (e.paramsPtr + 216#64) e.dqP 3168#64 ∗
                    (if 3168 = 0 then emp else ptsTo kpkSecPtr e.dqP e.kpkSec ∗
                      if e.dqP = .full then m.Block kpkSecPtr 3168 else emp)) ⊢
                    RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP e.kpkSec by
                  dsimp only [RustBoxSliceOwn]
                  refine Entails.trans ?_ (sepExists_intro _ kpkSecPtr)
                  simp only [BitVec.add_assoc, BitVec.reduceAdd, hkpkSec]
                  exact pure_sepConj_intro_left ⟨hkSecBox, hkpkSec ▸ hkSecLt63, hkSecNe, hkpkSec ▸ hkSecBnd⟩ (by sep_frame))
                ir_sep_apply (show (RustBoxSliceOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub ∗
                    RustBoxSliceOwn m.Block ((e.paramsPtr + 0xc0#64) + 16#64) e.dqP e.kpkSec) ⊢
                    KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec by
                  dsimp only [KemKeyPairOwn]; exact pure_sepConj_intro_left ⟨hkem, hkpkPub, hkpkSec⟩ Entails.rfl)
                ir_sep_apply hrepackPar
                rw [hlen1569]
                exact IRReachesExit.conseq (by sep_frame)
                  (hb41 ctPtr ctRest hct hctRestLen hctBox16 hctNe (by rw [hct, hlen1569] at hctBnd; exact hctBnd) hpreOk)
          · have hne_bv : BitVec.ofNat 64 (8#8 :: ctRest).length ≠ 0x621#64 := by
              intro heq; have ht := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hct_lt64] at ht; exact hlen1569 ht
            ir_branch_bv hne1569
            · ir_enter
              ir_sep_rw [← hsplit_b0]
              ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
              ir_sep_apply hforget_sec
              ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
              ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
              have hne1569' : (e.ctBs.length != 1569) = true := by
                rw [hct, bne_iff_ne]; exact hlen1569
              have heval_b51 : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                  .error (.badKeyLength e.ctBs.length) := by
                rw [heval_ct]; conv_lhs => rw [hct]
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                rw [← hct, hne1569']; rfl
              have htag34 :
                  ((8#64 &&& 281474976710655#64 ||| 9223372036854775808#64) + 26#64 : BitVec 64) =
                    speTagBaseWord + 34#64 := by decide
              rw [htag34]
              exact IRReachesExit.conseq (by sep_frame)
                (pqxdh_b57_ct_err e hsecNe heval_b51 (by decide) (by decide) (fun _ h => h)
                  (by omega) (by omega))
            · exfalso; exact hne_bv (by simpa [bne] using hne1569)
      · have hne8_bv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b0) ≠ 8#64 := by
          intro heq; apply hb0; have ht := congrArg (BitVec.truncate 8) heq; simpa using ht
        ir_branch_bv hne8
        · ir_enter
          ir_sep_rw [← hsplit_b0]
          ir_sep_apply (forget_u64 (e.ab 0 + 16#64) (BitVec.ofNat 64 secPre.length))
          ir_sep_apply hforget_sec
          ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 4832 (by decide))
          ir_sep_apply hrepackPar; ir_sep_apply hrepackCt
          have heval_b48 : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
              .error (.badKeyType b0) := by rw [heval_ct, hct]; simp [hb0]
          have htag31 : (9223372036854775839#64 : BitVec 64) = speTagBaseWord + 31#64 := by decide
          rw [htag31]
          exact IRReachesExit.conseq (by sep_frame)
            (pqxdh_b57_ct_err e hsecNe heval_b48 (by decide) (by decide) (fun _ h => h)
              (by omega) (by omega))
        · exfalso; exact hne8_bv (by simpa [bne] using hne8)

private theorem forget_ff32 (secBuf : BitVec 64) :
    (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
      ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) ⊢
    |==> ptsToUninit secBuf 32 := by
  have h1 := forget_ptsTo secBuf (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (by decide)
  have h2 := forget_ptsTo (secBuf + 16#64) (leBytes128 0xffffffffffffffffffffffffffffffff#128) 16 (by decide)
  refine Entails.trans (sepConj_mono h1 h2) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  exact uninit_merge secBuf 16 16 (by decide)

/-- Proves `B0..B40` of `pqxdhAcceptIR` uniformly for any `B41` continuation `hb41`. -/
theorem pqxdh_accept_b0_to_b41
    (e : PqxdhVDecEnv F kyberDecaps ctx m dp ep xp post tailPost exitHook)
    (hb41 : ∀ (secBuf ctPtr : BitVec 64) (pa sa : Nat) (secPre ctRest : List (BitVec 8)),
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      e.ctBs = 8#8 :: ctRest → ctRest.length = 1568 →
      e.ctBoxPtr.toNat + 16 ≤ 2 ^ 64 →
      ctPtr ≠ 0#64 → ctPtr.toNat + 1569 ≤ 2 ^ 64 →
      (match e.ourOpkKp with
        | none =>
          secPre = List.replicate 32 0xff#8 ++
            (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
            (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
            (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ∧
          secPre.length = 128
        | some opk =>
          secPre = List.replicate 32 0xff#8 ++
            (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList ++
            (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList ++
            (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList ++
            (x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList ∧
          secPre.length = 160) →
      pqxdhBobPreDecapsOk e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.ctBs e.ourOpkKp = true →
      mallocPhysCost 32 ≤ pa → mallocSlotsCost 32 ≤ sa →
      e.physAvail - pqxdhAcceptPhysNeed ≤ pa - mallocPhysCost 32 →
      e.slotsAvail - pqxdhAcceptSlotsNeed ≤ sa - mallocSlotsCost 32 →
      PqxdhReaches e 41 [.i64 e.paramsPtr, .i64 ctPtr, .i64 e.sretPtr]
        (ctx ∗ ptsToU64 (e.ab 0) .full 192#64 ∗ ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
          ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 secPre.length) ∗
          ptsToUninit (e.ab 0 + 24#64) 4832 ∗
          ptsToUninit e.sretPtr 104 ∗
          ptsTo secBuf .full secPre ∗
          ptsToUninit (secBuf + BitVec.ofNat 64 secPre.length) (192 - secPre.length) ∗
          m.Block secBuf 192 ∗
          RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
            e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
          ptsToU64 e.ctBoxPtr e.dqCt ctPtr ∗ ptsToU64 (e.ctBoxPtr + 8#64) e.dqCt 1569#64 ∗
          ptsTo ctPtr e.dqCt (8#8 :: ctRest) ∗ (if e.dqCt = .full then m.Block ctPtr 1569 else emp) ∗
          m.Heap pa sa)) :
    PqxdhReaches e 0 [.i64 e.sretPtr, .i64 e.paramsPtr]
      (ctx ∗ ptsToUninit (e.ab 0) 4856 ∗ ptsToUninit e.sretPtr 104 ∗
        RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
          e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess ∗
        RustBoxSliceOwn m.Block e.ctBoxPtr e.dqCt e.ctBs ∗
        m.Heap e.physAvail e.slotsAvail) := by
  ir_enter
  ir_sep_apply (uninit_split (e.ab 0) 760 4096 (by decide))
  ir_sep_apply (uninit_split (e.ab 0 + 760#64) 8 4088 (by decide))
  simp only [BitVec.add_assoc]
  ir_steps
  ir_sep_apply (forget_u64 (e.ab 0 + 760#64) 0#64)
  ir_sep_apply (uninit_merge_off (e.ab 0) 760 8 4088 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 760 4096 (by decide))
  dsimp only [RecipientParamsOwn]
  ir_exists pad6; ir_pure_left ⟨hpar304, hpad6⟩
  have hrepackParams :
      (IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk ∗
        KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp ∗
        IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk ∗
        PublicKeyAt (e.paramsPtr + 0xa0#64) e.dqP e.theirEk ∗
        KemKeyPairOwn m.Block (e.paramsPtr + 0xc0#64) e.dqP e.kpkPub e.kpkSec ∗
        ptsToU64 (e.paramsPtr + 0xe0#64) e.dqP e.ctBoxPtr ∗
        OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP e.ourOpkKp ∗
        ptsToU8 (e.paramsPtr + 0x129#64) e.dqP (if e.selfSess then 1#8 else 0#8) ∗
        ptsTo (e.paramsPtr + 0x12a#64) e.dqP pad6) ⊢
      RecipientParamsOwn m.Block e.paramsPtr e.ctBoxPtr e.dqP
        e.ourIk e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkPub e.kpkSec e.ourOpkKp e.selfSess := by
    dsimp only [RecipientParamsOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    exact pure_sepConj_intro_left ⟨hpar304, hpad6⟩ Entails.rfl
  ir_call (publicKeyIsCanonicalSpec (e.paramsPtr + 0xa0#64) e.dqP e.theirEk) with canRet
  · ir_pure_left hcanRet
    ir_steps
    by_cases hcan : publicKeyIsCanonicalPure e.theirEk = true
    · simp only [hcan, ↓reduceIte] at hcanRet
      ir_branch hbz
      · exfalso
        have h0 : (BitVec.truncate 32 canRet).getLsbD 0 = (1#32 : BitVec 32).getLsbD 0 :=
          congrArg (·.getLsbD 0) hcanRet
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
        have hb0 : canRet.getLsbD 0 = true := by simpa using h0
        rw [hb0] at hbz; cases hbz
      · ir_enter
        ir_call rustNoAllocShimSpec
        ir_steps
        have h192_le : mallocPhysCost 192 ≤ e.physAvail ∧ mallocSlotsCost 192 ≤ e.slotsAvail := by
          have := e.hpa0; have := e.hsa0; unfold pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed at *; omega
        ir_call (rdlAllocSpec m.Heap m.Block e.physAvail e.slotsAvail m.mallocStackNeed) with secBuf
        · ir_pure_left ⟨hsecNe, _, _, hsecBnd⟩
          ir_steps
          ir_branch hoom
          · exfalso; simp [hsecNe] at hoom
          · set pa1 := e.physAvail - mallocPhysCost 192
            set sa1 := e.slotsAvail - mallocSlotsCost 192
            have hpa1_32 : mallocPhysCost 32 ≤ pa1 := by
              have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
            have hsa1_32 : mallocSlotsCost 32 ≤ sa1 := by
              have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
            ir_enter
            ir_sep_apply (uninit_split (e.ab 0) 24 4832 (by decide))
            ir_sep_apply (uninit_split (e.ab 0) 16 8 (by decide))
            ir_sep_apply (uninit_split (e.ab 0 + 24#64) 24 4808 (by decide))
            ir_sep_apply (uninit_split secBuf 32 160 (by decide))
            dsimp only [KeyPairAt, IdentityKeyAt]
            simp only [BitVec.add_assoc]
            ir_steps
            ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (e.ab 0 + 24#64)
                (e.paramsPtr + 0x60#64) (e.paramsPtr + 0x80#64) e.dqP e.dqP
                e.ourSpkKp.privateKey e.theirIk.publicKey pa1 sa1))
            · dsimp only [CurveAgreementResultOwn]
              set dh1 := (x25519Ref e.ourSpkKp.privateKey.bytes e.theirIk.publicKey.bytes).toList
              have hdh1_len : dh1.length = 32 := (x25519Ref _ _).toList_length
              by_cases hdh1z : (dh1 == List.replicate 32 0#8) = true
              · simp only [hdh1z, ↓reduceIte]
                ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
                ir_steps
                ir_branch heq1
                · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 32#64)
                  ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
                  ir_sep_apply (forget_u64 (e.ab 0 + 32#64) (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                  ir_sep_apply (forget_u64 (e.ab 0 + 40#64) (word64OfBytesLE (pad15.drop 7) 0))
                  ir_sep_apply (forget_ff32 secBuf)
                  ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
                  ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
                  ir_sep_apply (uninit_merge secBuf 32 160 (by decide))
                  ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                      PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                      KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                  ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                      IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                  ir_sep_apply hrepackParams
                  have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                      .error .invalidKeyAgreement := by
                    unfold pqxdhAcceptEval; dsimp only; rw [hcan]; dsimp only [dh1] at hdh1z
                    rw [hdh1z]; rfl
                  exact IRReachesExit.conseq (by sep_frame)
                    (pqxdh_b15_dh_err e (by simp [hpad15]) hsecNe heval
                      (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                      (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                · exfalso; revert heq1; decide
              · have hdh1f : (dh1 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh1z
                simp only [hdh1f, Bool.false_eq_true, ↓reduceIte]
                ir_pure_left _
                dsimp only [RustBoxSliceOwn]
                ir_exists dh1Buf; ir_pure_left ⟨_, _, hdh1Ne, hdh1Bnd⟩
                simp only [hdh1_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                ir_steps
                ir_branch heq1
                · exfalso; revert heq1; decide
                · ir_enter
                  ir_branch hcs1
                  · exfalso; revert hcs1; decide
                  · ir_enter
                    ir_branch hdh1z'
                    · exfalso; simp at hdh1z'
                    · ir_enter
                      ir_sep_apply (uninit_split (secBuf + 32#64) 32 128 (by decide))
                      simp only [BitVec.add_assoc]
                      ir_call (memcpyUninitSpec .full dh1)
                      · ir_pure_left _; ir_steps
                        ir_sep_apply (forget_ptsTo dh1Buf dh1 32 hdh1_len)
                        set pa2 := pa1 - mallocPhysCost 32
                        set sa2 := sa1 - mallocSlotsCost 32
                        ir_call (freeBlockNoRefundSpec m.Heap m.Block dh1Buf 32 pa2 sa2 m.freeStackNeed)
                        · ir_steps
                          have hpa2_32 : mallocPhysCost 32 ≤ pa2 := by
                            have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
                          have hsa2_32 : mallocSlotsCost 32 ≤ sa2 := by
                            have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
                          ir_enter
                          ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                          ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh1Buf)
                          ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                          ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                          ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
                          dsimp only [IdentityKeyPairAt]
                          ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (e.ab 0 + 24#64)
                              (e.paramsPtr + 0x20#64) (e.paramsPtr + 0xa0#64) e.dqP e.dqP
                              e.ourIdSk e.theirEk pa2 sa2))
                          · dsimp only [CurveAgreementResultOwn]
                            set dh2 := (x25519Ref e.ourIdSk.bytes e.theirEk.bytes).toList
                            have hdh2_len : dh2.length = 32 := (x25519Ref _ _).toList_length
                            by_cases hdh2z : (dh2 == List.replicate 32 0#8) = true
                            · simp only [hdh2z, ↓reduceIte]
                              ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                              ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
                              ir_steps
                              ir_branch heq2
                              · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 64#64)
                                ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
                                ir_sep_apply (forget_u64 (e.ab 0 + 32#64) (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                                ir_sep_apply (forget_u64 (e.ab 0 + 40#64) (word64OfBytesLE (pad15.drop 7) 0))
                                ir_sep_apply (forget_ff32 secBuf)
                                ir_sep_apply (forget_ptsTo (secBuf + 32#64) dh1 32 hdh1_len)
                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
                                ir_sep_apply (uninit_merge secBuf 32 32 (by decide))
                                ir_sep_apply (uninit_merge secBuf 64 128 (by decide))
                                ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                                    PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                                    IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                    dsimp only [IdentityKeyPairAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                                    PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                                    KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                                    IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                                ir_sep_apply hrepackParams
                                have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                                    .error .invalidKeyAgreement := by
                                  unfold pqxdhAcceptEval; dsimp only; rw [hcan]
                                  dsimp only [dh1] at hdh1f; dsimp only [dh2] at hdh2z
                                  rw [hdh1f, hdh2z]; rfl
                                exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
                                  (pqxdh_b15_dh_err e (by simp [hpad15]) hsecNe heval
                                    (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                    (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                              · exfalso; revert heq2; decide
                            · have hdh2f : (dh2 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh2z
                              simp only [hdh2f, Bool.false_eq_true, ↓reduceIte]
                              ir_pure_left _
                              dsimp only [RustBoxSliceOwn]
                              ir_exists dh2Buf; ir_pure_left ⟨_, _, hdh2Ne, hdh2Bnd⟩
                              simp only [hdh2_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                              ir_steps
                              ir_branch heq2
                              · exfalso; revert heq2; decide
                              · ir_enter; ir_steps
                                ir_branch hhi2
                                · exfalso; revert hhi2; decide
                                · ir_enter
                                  ir_branch hdh2z'
                                  · exfalso; simp at hdh2z'
                                  · ir_enter
                                    ir_sep_apply (uninit_split (secBuf + 64#64) 32 96 (by decide))
                                    simp only [BitVec.add_assoc]
                                    ir_call (memcpyUninitSpec .full dh2)
                                    · ir_pure_left _; ir_steps
                                      ir_sep_apply (forget_ptsTo dh2Buf dh2 32 hdh2_len)
                                      set pa3 := pa2 - mallocPhysCost 32
                                      set sa3 := sa2 - mallocSlotsCost 32
                                      ir_call (freeBlockNoRefundSpec m.Heap m.Block dh2Buf 32 pa3 sa3 m.freeStackNeed)
                                      · ir_steps
                                        have hpa3_32 : mallocPhysCost 32 ≤ pa3 := by
                                          have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
                                        have hsa3_32 : mallocSlotsCost 32 ≤ sa3 := by
                                          have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
                                        ir_enter
                                        ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                                        ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh2Buf)
                                        ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                                        ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
                                        ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (e.ab 0 + 24#64)
                                            (e.paramsPtr + 0x60#64) (e.paramsPtr + 0xa0#64) e.dqP e.dqP
                                            e.ourSpkKp.privateKey e.theirEk pa3 sa3))
                                        · dsimp only [CurveAgreementResultOwn]
                                          set dh3 := (x25519Ref e.ourSpkKp.privateKey.bytes e.theirEk.bytes).toList
                                          have hdh3_len : dh3.length = 32 := (x25519Ref _ _).toList_length
                                          by_cases hdh3z : (dh3 == List.replicate 32 0#8) = true
                                          · simp only [hdh3z, ↓reduceIte]
                                            ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                                            ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
                                            ir_steps
                                            ir_branch hne3
                                            · exfalso; revert hne3; decide
                                            · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 96#64)
                                              ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 1#64)
                                              ir_sep_apply (forget_u64 (e.ab 0 + 32#64) (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                                              ir_sep_apply (forget_u64 (e.ab 0 + 40#64) (word64OfBytesLE (pad15.drop 7) 0))
                                              ir_sep_apply (forget_ff32 secBuf)
                                              ir_sep_apply (forget_ptsTo (secBuf + 32#64) dh1 32 hdh1_len)
                                              ir_sep_apply (forget_ptsTo (secBuf + 64#64) dh2 32 hdh2_len)
                                              ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
                                              ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
                                              ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
                                              ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
                                              ir_sep_apply (uninit_merge secBuf 32 32 (by decide))
                                              ir_sep_apply (uninit_merge secBuf 64 32 (by decide))
                                              ir_sep_apply (uninit_merge secBuf 96 96 (by decide))
                                              ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                                                  PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                                                  IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                    dsimp only [IdentityKeyPairAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                              ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                                                  PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                                                  KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                              ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                                                  IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                                              ir_sep_apply hrepackParams
                                              have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                                                  .error .invalidKeyAgreement := by
                                                unfold pqxdhAcceptEval; dsimp only; rw [hcan]
                                                dsimp only [dh1] at hdh1f; dsimp only [dh2] at hdh2f; dsimp only [dh3] at hdh3z
                                                rw [hdh1f, hdh2f, hdh3z]; rfl
                                              exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
                                                (pqxdh_b15_dh_err e (by simp [hpad15]) hsecNe heval
                                                  (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                  (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                                          · have hdh3f : (dh3 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh3z
                                            simp only [hdh3f, Bool.false_eq_true, ↓reduceIte]
                                            ir_pure_left _
                                            dsimp only [RustBoxSliceOwn]
                                            ir_exists dh3Buf; ir_pure_left ⟨_, _, hdh3Ne, hdh3Bnd⟩
                                            simp only [hdh3_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                            ir_steps
                                            ir_branch hne3
                                            · ir_enter; ir_steps
                                              ir_branch hhi3
                                              · exfalso; revert hhi3; decide
                                              · ir_enter
                                                ir_branch hdh3z'
                                                · exfalso; simp at hdh3z'
                                                · ir_enter
                                                  ir_sep_apply (uninit_split (secBuf + 96#64) 32 64 (by decide))
                                                  simp only [BitVec.add_assoc]
                                                  ir_call (memcpyUninitSpec .full dh3)
                                                  · ir_pure_left _; ir_steps
                                                    ir_sep_apply (forget_ptsTo dh3Buf dh3 32 hdh3_len)
                                                    set pa4 := pa3 - mallocPhysCost 32
                                                    set sa4 := sa3 - mallocSlotsCost 32
                                                    ir_call (freeBlockNoRefundSpec m.Heap m.Block dh3Buf 32 pa4 sa4 m.freeStackNeed)
                                                    · ir_sep_apply (forget_u64 (e.ab 0 + 24#64) 0#64)
                                                      ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh3Buf)
                                                      ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
                                                      set sec128 := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
                                                      have hsec128_len : sec128.length = 128 := by
                                                        simp [sec128, hdh1_len, hdh2_len, hdh3_len]
                                                      have hmerge128 :
                                                          (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                            ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                            ptsTo (secBuf + 32#64) .full dh1 ∗
                                                            ptsTo (secBuf + 64#64) .full dh2 ∗
                                                            ptsTo (secBuf + 96#64) .full dh3) ⊢
                                                          ptsTo secBuf .full sec128 := by
                                                        have h0 : (ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128) ∗
                                                            ptsTo (secBuf + 16#64) .full (leBytes128 0xffffffffffffffffffffffffffffffff#128)) =
                                                            ptsTo secBuf .full (List.replicate 32 0xff#8) := by
                                                          rw [← ff32_eq_qpair, ptsTo_append (addr := secBuf) (by decide)]
                                                          rfl
                                                        have h1 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8) (bs2 := dh1) (by simp [hdh1_len])).symm
                                                        have h2 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1) (bs2 := dh2) (by simp [hdh1_len, hdh2_len])).symm
                                                        have h3 := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := List.replicate 32 0xff#8 ++ dh1 ++ dh2) (bs2 := dh3) (by simp [hdh1_len, hdh2_len, hdh3_len])).symm
                                                        simp only [List.length_replicate, List.length_append, hdh1_len, hdh2_len] at h1 h2 h3
                                                        sep_rw [h0]; sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; exact Entails.rfl
                                                      ir_sep_apply hmerge128
                                                      cases hopk : e.ourOpkKp with
                                                      | none =>
                                                        dsimp only [OptKeyPairAt]
                                                        ir_exists pad64; ir_pure_left hpad64
                                                        ir_steps
                                                        ir_branch hopk_eq
                                                        · exfalso; revert hopk_eq; decide
                                                        · ir_enter
                                                          ir_sep_apply (show (ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 0#8 ∗
                                                              ptsTo ((e.paramsPtr + 0xe8#64) + 1#64) e.dqP pad64) ⊢
                                                              OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP none by
                                                            dsimp only [OptKeyPairAt]
                                                            refine Entails.trans ?_ (sepExists_intro _ pad64)
                                                            exact pure_sepConj_intro_left hpad64 Entails.rfl)
                                                          ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                                                              PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                                                              IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                    dsimp only [IdentityKeyPairAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                          ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                                                              PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                                                              KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                          ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                                                              IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                                                          rw [← hopk]
                                                          ir_sep_apply hrepackParams
                                                          ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
                                                          exact IRReachesExit.conseq (by
                                                            rw [hsec128_len]; dsimp only [RustBoxSliceOwn]; sep_frame)
                                                            (pqxdh_b37_ct_stage e hsecNe hsecBnd hcan hdh1f hdh2f hdh3f
                                                              (by rw [hopk]; exact ⟨rfl, hsec128_len⟩)
                                                              (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                              (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                              (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                              (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                              fun ctPtr ctRest hct hctRest hctBox16 hctNe hctBnd hpreOk =>
                                                                hb41 secBuf ctPtr pa4 sa4 sec128 ctRest hsecNe hsecBnd hct hctRest hctBox16 hctNe hctBnd
                                                                  (by rw [hopk]; exact ⟨rfl, hsec128_len⟩) hpreOk
                                                                  (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                  (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                                  (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                  (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                                                      | some opk =>
                                                        dsimp only [OptKeyPairAt, KeyPairAt]
                                                        ir_steps
                                                        ir_branch hopk_eq
                                                        · have hpa4_32 : mallocPhysCost 32 ≤ pa4 := by
                                                            have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega
                                                          have hsa4_32 : mallocSlotsCost 32 ≤ sa4 := by
                                                            have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega
                                                          ir_enter
                                                          have ha109 : ((e.paramsPtr + (232 : BitVec 64)) + 1#64) + 32#64 = e.paramsPtr + (265 : BitVec 64) := by bv_omega
                                                          rw [ha109]
                                                          ir_call (abiCallSpecSret 2 0 (privateKeyCalculateAgreementSpec m (e.ab 0 + 24#64)
                                                              (e.paramsPtr + 0x109#64) (e.paramsPtr + 0xa0#64) e.dqP e.dqP
                                                              opk.privateKey e.theirEk pa4 sa4))
                                                          · dsimp only [CurveAgreementResultOwn]
                                                            set dh4 := (x25519Ref opk.privateKey.bytes e.theirEk.bytes).toList
                                                            have hdh4_len : dh4.length = 32 := (x25519Ref _ _).toList_length
                                                            by_cases hdh4z : (dh4 == List.replicate 32 0#8) = true
                                                            · simp only [hdh4z, ↓reduceIte]
                                                              ir_exists pad15; ir_pure_left ⟨_, hpad15⟩
                                                              have hsp_tag : ptsToU64 (e.ab 0 + 24#64) .full 1#64 =
                                                                  (ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗ ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
                                                                unfold ptsToU64 ptsToU32
                                                                have h1 : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
                                                                rw [h1, ptsTo_append (by decide)]
                                                                simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
                                                              ir_sep_apply (split_dh_err_pad15 (e.ab 0) pad15 hpad15)
                                                              ir_sep_rw [hsp_tag]
                                                              ir_steps
                                                              ir_branch hbz4
                                                              · exfalso; revert hbz4; decide
                                                              · ir_sep_apply (forget_u64 (e.ab 0 + 16#64) 128#64)
                                                                ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (leBytes32 1#32) 4 (by simp))
                                                                ir_sep_apply (forget_ptsTo (e.ab 0 + 28#64) (leBytes32 0#32) 4 (by simp))
                                                                ir_sep_apply (forget_u64 (e.ab 0 + 32#64) (word64OfBytesLE (3#8 :: pad15.take 7) 0))
                                                                ir_sep_apply (forget_u64 (e.ab 0 + 40#64) (word64OfBytesLE (pad15.drop 7) 0))
                                                                ir_sep_apply (forget_ptsTo secBuf sec128 128 hsec128_len)
                                                                ir_sep_apply (uninit_merge_off (e.ab 0) 24 4 4 (by decide))
                                                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 8 8 (by decide))
                                                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 16 8 (by decide))
                                                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 24 8 (by decide))
                                                                ir_sep_apply (uninit_merge_off (e.ab 0) 16 32 4808 (by decide))
                                                                ir_sep_apply (uninit_merge secBuf 128 64 (by decide))
                                                                rw [← ha109]
                                                                ir_sep_apply (show (ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
                                                                    PublicKeyAt ((e.paramsPtr + 0xe8#64) + 1#64) e.dqP opk.publicKey ∗
                                                                    PrivateKeyAt (((e.paramsPtr + 0xe8#64) + 1#64) + 32#64) e.dqP opk.privateKey) ⊢
                                                                    OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP (some opk) from by
                                                                  dsimp only [OptKeyPairAt, KeyPairAt]
                                                                  refine pure_sepConj_intro_left (by bv_omega) ?_
                                                                  exact sepConj_mono_right _ (pure_sepConj_intro_left (by bv_omega) Entails.rfl))
                                                                ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                                                                    PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                                                                    IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                    dsimp only [IdentityKeyPairAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                                ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                                                                    PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                                                                    KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                                ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                                                                    IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                                                                rw [← hopk]
                                                                ir_sep_apply hrepackParams
                                                                have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
                                                                    .error .invalidKeyAgreement := by
                                                                  unfold pqxdhAcceptEval; dsimp only; rw [hcan]
                                                                  dsimp only [dh1] at hdh1f; dsimp only [dh2] at hdh2f
                                                                  dsimp only [dh3] at hdh3f; dsimp only [dh4] at hdh4z
                                                                  rw [hdh1f, hdh2f, hdh3f, hopk]; dsimp only; rw [hdh4z]; rfl
                                                                exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
                                                                  (pqxdh_b32_dh4_err e (by simp [hpad15]) hsecNe heval
                                                                    (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                    (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                                                            · have hdh4f : (dh4 == List.replicate 32 0#8) = false := Bool.eq_false_iff.mpr hdh4z
                                                              simp only [hdh4f, Bool.false_eq_true, ↓reduceIte]
                                                              ir_pure_left _
                                                              dsimp only [RustBoxSliceOwn]
                                                              ir_exists dh4Buf; ir_pure_left ⟨_, _, hdh4Ne, hdh4Bnd⟩
                                                              simp only [hdh4_len, show ¬(32 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
                                                              have hsp_tag0 : ptsToU64 (e.ab 0 + 24#64) .full 0#64 =
                                                                  (ptsToU32 (e.ab 0 + 24#64) .full 0#32 ∗ ptsToU32 (e.ab 0 + 28#64) .full 0#32) := by
                                                                unfold ptsToU64 ptsToU32
                                                                have h1 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
                                                                rw [h1, ptsTo_append (by decide)]
                                                                simp [AtomSep.Pure.leBytes32_length, BitVec.add_assoc]
                                                              ir_sep_rw [hsp_tag0]
                                                              ir_steps
                                                              ir_branch hbz4
                                                              · set pa5 := pa4 - mallocPhysCost 32
                                                                set sa5 := sa4 - mallocSlotsCost 32
                                                                ir_enter
                                                                have hpackVec :
                                                                    (ptsToU64 (e.ab 0) .full 192#64 ∗
                                                                      ptsToU64 (e.ab 0 + 8#64) .full secBuf ∗
                                                                      ptsToU64 (e.ab 0 + 16#64) .full 128#64 ∗
                                                                      ptsTo secBuf .full sec128 ∗
                                                                      ptsToUninit (secBuf + 128#64) 64 ∗
                                                                      m.Block secBuf 192) ⊢
                                                                    RustVecU8CapOwn m.Block (e.ab 0) .full 192 sec128 := by
                                                                  dsimp only [RustVecU8CapOwn]
                                                                  refine Entails.trans ?_ (sepExists_intro _ secBuf)
                                                                  simp only [hsec128_len, show ¬(192 = 0) by decide, ↓reduceIte]
                                                                  exact pure_sepConj_intro_left
                                                                    ⟨by simpa using e.ab0_bnd 0 24 (by decide), by decide, by decide, hsecNe, hsecBnd⟩
                                                                    (by sep_frame)
                                                                ir_sep_apply hpackVec
                                                                ir_call (vecAppendElementsSpec m.Heap m.Block (e.ab 0) dh4Buf .full 192 sec128 dh4 pa5 sa5
                                                                    (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))
                                                                · simp only [vecAppendCapAfter, vecAppendPhysAfter, vecAppendSlotsAfter,
                                                                    hsec128_len, hdh4_len, show 128 + 32 ≤ 192 by decide, ↓reduceIte]
                                                                  ir_steps
                                                                  ir_branch hdh4z'
                                                                  · exfalso; simp at hdh4z'
                                                                  · ir_enter
                                                                    ir_sep_apply (forget_ptsTo dh4Buf dh4 32 hdh4_len)
                                                                    ir_call (freeBlockNoRefundSpec m.Heap m.Block dh4Buf 32 pa5 sa5 m.freeStackNeed)
                                                                    · ir_steps
                                                                      dsimp only [RustVecU8CapOwn]
                                                                      ir_exists secBuf'; ir_pure_left ⟨_, _, _, hsecNe', hsecBnd'⟩
                                                                      simp only [show ¬(192 = 0) by decide, ↓reduceIte]
                                                                      ir_sep_apply (forget_ptsTo (e.ab 0 + 24#64) (leBytes32 0#32) 4 (by simp))
                                                                      ir_sep_apply (forget_ptsTo (e.ab 0 + 28#64) (leBytes32 0#32) 4 (by simp))
                                                                      ir_sep_apply (forget_u64 (e.ab 0 + 32#64) dh4Buf)
                                                                      ir_sep_apply (forget_u64 (e.ab 0 + 40#64) 32#64)
                                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 4 4 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 8 8 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 16 8 (by decide))
                                                                      ir_sep_apply (uninit_merge_off (e.ab 0) 24 24 4808 (by decide))
                                                                      rw [← ha109]
                                                                      ir_sep_apply (show (ptsToU8 (e.paramsPtr + 0xe8#64) e.dqP 1#8 ∗
                                                                          PublicKeyAt (e.paramsPtr + (232#64 + 1#64)) e.dqP opk.publicKey ∗
                                                                          PrivateKeyAt (((e.paramsPtr + 0xe8#64) + 1#64) + 32#64) e.dqP opk.privateKey) ⊢
                                                                          OptKeyPairAt (e.paramsPtr + 0xe8#64) e.dqP (some opk) from by
                                                                        dsimp only [OptKeyPairAt, KeyPairAt]
                                                                        rw [show (e.paramsPtr + 0xe8#64) + 1#64 = e.paramsPtr + (232#64 + 1#64) by bv_omega]
                                                                        refine pure_sepConj_intro_left (by bv_omega) ?_
                                                                        refine sepConj_mono_right _ (pure_sepConj_intro_left (by bv_omega) ?_)
                                                                        rw [show (e.paramsPtr + (232#64 + 1#64)) + 32#64 = ((e.paramsPtr + 0xe8#64) + 1#64) + 32#64 by bv_omega]
                                                                        exact Entails.rfl)
                                                                      ir_sep_apply (show (IdentityKeyAt e.paramsPtr e.dqP e.ourIk ∗
                                                                          PrivateKeyAt (e.paramsPtr + 0x20#64) e.dqP e.ourIdSk) ⊢
                                                                          IdentityKeyPairAt e.paramsPtr e.dqP e.ourIk e.ourIdSk from by
                    dsimp only [IdentityKeyPairAt]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                                      ir_sep_apply (show (PublicKeyAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp.publicKey ∗
                                                                          PrivateKeyAt (e.paramsPtr + 0x60#64) e.dqP e.ourSpkKp.privateKey) ⊢
                                                                          KeyPairAt (e.paramsPtr + 0x40#64) e.dqP e.ourSpkKp from by
                  dsimp only [KeyPairAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl)
                                                                      ir_sep_apply (show PublicKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk.publicKey ⊢
                                                                          IdentityKeyAt (e.paramsPtr + 0x80#64) e.dqP e.theirIk from Entails.rfl)
                                                                      rw [← hopk]
                                                                      ir_sep_apply hrepackParams
                                                                      have hsec160_len : (sec128 ++ dh4).length = 160 := by
                                                                        rw [List.length_append, hsec128_len, hdh4_len]
                                                                      exact IRReachesExit.conseq (by dsimp only [RustBoxSliceOwn]; sep_frame)
                                                                        (pqxdh_b37_ct_stage e hsecNe' hsecBnd' hcan hdh1f hdh2f hdh3f
                                                                          (by rw [hopk]; exact ⟨rfl, hsec160_len, hdh4f⟩)
                                                                          (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                          (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                                          (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                          (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                                          fun ctPtr ctRest hct hctRest hctBox16 hctNe hctBnd hpreOk =>
                                                                            hb41 secBuf' ctPtr pa5 sa5 (sec128 ++ dh4) ctRest hsecNe' hsecBnd' hct hctRest hctBox16 hctNe hctBnd
                                                                              (by rw [hopk]; exact ⟨rfl, hsec160_len⟩) hpreOk
                                                                              (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                              (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega)
                                                                              (by have := e.hpa0; unfold pqxdhAcceptPhysNeed at *; omega)
                                                                              (by have := e.hsa0; unfold pqxdhAcceptSlotsNeed at *; omega))
                                                                · exact ⟨rfl, rfl, by simp [hdh4_len], by simp [hdh4_len], by omega,
                                                                    by dsimp only [VecAppendBudgetOk]; simp [hsec128_len, hdh4_len]⟩
                                                              · exfalso; revert hbz4; decide
                                                          · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa4_32, hsa4_32⟩
                                                        · exfalso; revert hopk_eq; decide
                                                  · exact ⟨by rw [hdh3_len]; rfl, by bv_omega, by rw [hdh3_len] at hdh3Bnd; exact hdh3Bnd⟩
                                            · exfalso; revert hne3; decide
                                        · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa3_32, hsa3_32⟩
                                    · exact ⟨by rw [hdh2_len]; rfl, by bv_omega, by rw [hdh2_len] at hdh2Bnd; exact hdh2Bnd⟩
                          · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa2_32, hsa2_32⟩
                      · exact ⟨by rw [hdh1_len]; rfl, by bv_omega, by rw [hdh1_len] at hdh1Bnd; exact hdh1Bnd⟩
            · exact ⟨rfl, rfl, rfl, e.ab0_bnd 24 24 (by decide), hpa1_32, hsa1_32⟩
        · exact ⟨by decide, by decide, by decide, by decide, h192_le.1, h192_le.2⟩
    · have hcanF : publicKeyIsCanonicalPure e.theirEk = false := by
        cases h : publicKeyIsCanonicalPure e.theirEk <;> simp_all
      simp only [hcanF] at hcanRet
      ir_branch hbz
      · ir_sep_apply hrepackParams
        have heval : pqxdhAcceptEval F kyberDecaps e.ourIdSk e.ourSpkKp e.theirIk e.theirEk e.kpkSec e.ctBs e.ourOpkKp =
            .error (.invalidMessage .preKey .decryptionFailed) := by unfold pqxdhAcceptEval; simp [hcanF]
        exact IRReachesExit.conseq (by sep_frame) (pqxdh_b6_not_canonical e heval)
      · exfalso
        have h0 : (BitVec.truncate 32 canRet).getLsbD 0 = (0#32 : BitVec 32).getLsbD 0 :=
          congrArg (·.getLsbD 0) hcanRet
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h0
        have hb0 : canRet.getLsbD 0 = false := by simpa using h0
        rw [hb0] at hbz; cases hbz
  · exact ⟨rfl, by bv_omega⟩

end PqxdhVDec

end LibsignalBinary.Proofs.Protocol.Pqxdh3VDecBase
