/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild5a
import LibsignalBinary.Proofs.Protocol.Pqxdh4b
import GeneratedLean.ProtocolAtoms

/-!
# `ratchet::initialize_bob_session` & `SampleNTT` Divergence (`LibsignalBinary.Proofs.Protocol.Pqxdh4`)

Proves `0-sorry` the terminating `AbiCallOk` contract (`initialize_bob_session_ok` /
`initialize_bob_session_sym_ok`, `rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`)
and the `SampleNttStuckPost` divergence propagation theorem (`initialize_bob_session_stuck`,
matching `Cli.ExtDepsProtocol.initialize_bob_session_stuck`) for `P123`
`libsignal_protocol::ratchet::initialize_bob_session` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk Reaches
  StackBelow regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append emp_sepConj sepExists_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCoreCtx
  ProtocolSessionCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt IdentityKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SpqrRawParamsOwn ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo
  SimdCsEq simdCsEq_refl simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (sessionStateWithSenderChainStackNeed)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptSym initializeBobSessionSym
  OptKeyPairAt HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn
  pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn pqxdhAcceptSpec
  leBytes128_pair_of_len32 simdCsEq_trans_csp reaches_split_uninit
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack
  initializeBobSessionSpec BobSavedRegs reaches_merge_uninit'
  sampleNttStuckPost_absorb_frame step_atom_call26_enter init_bob_err_branch_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4b (
  ro16_ptsTo_extract init_bob_ok_tail
)
open LibsignalBinary.Generated.Protocol (cst16_off470Atom cst16_off470AtomId)

/-! ## 1. `Ok` Path Stage 1 (`+0x38 .. +0x16c`: `spqr::initial_state` + Continuation) -/

private theorem ite_selfSess_maxJump (t e : BitVec 64) (selfSess : Bool)
    (ht : BitVec.truncate 32 t = 25000#32)
    (he : BitVec.truncate 32 e = 0xffffffff#32) :
    BitVec.truncate 32
      (if (BitVec.zeroExtend 32 (if selfSess then 1#8 else 0#8) == BitVec.truncate 32 0#64) = true
       then t else e) =
      (if selfSess then 0xffffffff#32 else 25000#32) := by
  cases selfSess
  · change BitVec.truncate 32 (if true = true then t else e) = 25000#32; simp [ht]
  · change BitVec.truncate 32 (if false = true then t else e) = 0xffffffff#32; simp [he]

private theorem pack_spqr_params (p authPtr : BitVec 64) (pqrKey pad4 : List (BitVec 8))
    (maxJump : BitVec 32)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (haNe : authPtr ≠ 0#64) (haBnd : authPtr.toNat + 32 ≤ 2 ^ 64)
    (hpqr32 : pqrKey.length = 32) :
    (ptsTo p .full (leBytes64 authPtr ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64))) ∗
      ptsTo (p + 16#64) .full (leBytes32 maxJump) ∗
      ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0)) ∗
      ptsTo (p + 36#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
    SpqrRawParamsOwn p authPtr .full .full pqrKey maxJump 2000#32 1#32 1#32 1#32 := by
  have hcst470 : leBytes128 (word128OfBytesLE cst16_off470Atom.bytes 0) =
      leBytes32 2000#32 ++ (leBytes32 1#32 ++ (leBytes32 1#32 ++ leBytes32 1#32)) := by decide
  have hw32 : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = BitVec.ofNat 64 pqrKey.length := by
    rw [hpqr32]; rfl
  rw [hcst470, hw32,
      ptsTo_append (addr := p) (by simp),
      show (leBytes64 authPtr).length = 8 by simp,
      ptsTo_append (addr := p + 20#64) (by simp),
      show (leBytes32 2000#32).length = 4 by simp,
      ptsTo_append (addr := (p + 20#64) + 4#64) (by simp),
      show (leBytes32 1#32).length = 4 by simp,
      ptsTo_append (addr := ((p + 20#64) + 4#64) + 4#64) (by simp),
      show (leBytes32 1#32).length = 4 by simp]
  dsimp only [SpqrRawParamsOwn, ptsToU64, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hp, hpad4, haNe, by omega, by omega⟩, emp_sepConj]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem init_bob_ok_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {r38 : MachineRegs}
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (rk pqrKey : List (BitVec 8)) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed pa1 sa1 subStack : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 768 ≤ rb0.sp.toNat)
    (hsn_sub : initBobPostAcceptSubStack m ≤ subStack)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpa1 : initBobPostAcceptPhysNeed ≤ pa1)
    (hsa1 : initBobPostAcceptSlotsNeed ≤ sa1)
    (hpa_out : physAvail - physNeed ≤ pa1 - initBobPostAcceptPhysNeed)
    (hsa_out : slotsAvail - slotsNeed ≤ sa1 - initBobPostAcceptSlotsNeed)
    (hpre : P ⊢ ctx ∗ regsOwn r38 ∗ StackBelow (rb0.sp - 768#64) subStack ∗
      ptsToUninit (rb0.sp - 768#64) 280 ∗
      PqxdhAcceptResultOwn m.Block ((rb0.sp - 768#64) + 0x118#64) .full (.ok (rk, ck, pqrKey)) ∗
      ptsToUninit ((rb0.sp - 768#64) + 384#64) 288 ∗
      BobSavedRegs (rb0.sp - 768#64) rb0 ∗
      ptsToUninit sretPtr 344 ∗
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
      m.Heap pa1 sa1)
    (hr_sp : r38.sp = rb0.sp - 768#64)
    (hr19 : r38.x19 = sretPtr)
    (hr20 : r38.x20 = ourRatchetKpPtr)
    (hr21 : r38.x21 = paramsPtr)
    (hr27 : r38.x27 = (rb0.sp - 768#64) + 0x118#64)
    (hsimd0 : SimdCsEq rb0 r38) :
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : DefsLayout.ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + 0x38#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (768 + subStack) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          SessionStructureResultOwn m.Block sretPtr .full (.ok { sd0 with senderChain := some newSc }) ∗
          RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
            ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
          m.Heap pa sa)) := by
  dsimp only
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcst470 : ctx ⊢ ptsTo (pl.atomAddr cst16_off470AtomId) .discarded cst16_off470Atom.bytes :=
    Entails.trans hrat (Entails.trans (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
      (ro16_ptsTo_extract cst16_off470Atom pl))
  have hvf0 := hpl.no_veneers initializeBobSessionAtom.id 0xf0
  have hsp_lt := rb0.sp.isLt
  have hsn_spqr : 65536 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ subStack := by
    dsimp only [initBobPostAcceptSubStack] at hsn_sub
    simp only [Nat.max_eq_max] at hsn_sub ⊢; omega
  have hsn_tail : sessionStateWithSenderChainStackNeed m ≤ subStack := by
    dsimp only [initBobPostAcceptSubStack] at hsn_sub
    simp only [Nat.max_eq_max] at hsn_sub ⊢; omega
  dsimp only [initBobPostAcceptPhysNeed, initBobPostAcceptSlotsNeed]
    at hpa1 hsa1 hpa_out hsa_out
  dsimp only [PqxdhAcceptResultOwn, HandshakeKeysAt, ChainKeyAt, RecipientParamsOwn,
    IdentityKeyPairAt, ptsToU32, ptsToU8]
  sym_open_inv as ⟨pad6, hacc104, _, hrk32, hpqr32, _, hp304, hpad6, hpair64⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hsplit32 : ∀ (p : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
      ptsTo p .full bs =
        (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
          ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
    intro p bs hbs
    conv_lhs => rw [← leBytes128_pair_of_len32 hbs]
    rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
        show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by
          simp [Carbon.Pure.leBytes128_length]]
  rw [hsplit32 (((rb0.sp - 768#64) + 0x118#64) + 4#64) rk hrk32,
      hsplit32 ((((rb0.sp - 768#64) + 0x118#64) + 4#64) + 0x20#64) pqrKey hpqr32,
      hsplit32 ((((rb0.sp - 768#64) + 0x118#64) + 4#64) + 0x40#64) (keyToBytes32 ck.key) hck32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr_eq : r38 =
      { r38 with sp := rb0.sp - 768#64, x19 := sretPtr, x20 := ourRatchetKpPtr,
                 x21 := paramsPtr, x27 := (rb0.sp - 768#64) + 280#64 } := by
    cases r38; subst hr_sp hr19 hr20 hr21 hr27; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0xb4
  -- All loads from `[sp + 280 .. sp + 384]` are complete; reclaim into `ptsToUninit (sp + 280) 104`
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 280#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 284#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 300#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 316#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 332#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 348#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 364#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 380#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 4 16 20 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 20 16 36 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 36 16 52 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 52 16 68 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 68 16 84 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 84 16 100 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 280#64) 100 4 104 rfl
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xe8
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst470
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0xf0
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Prepare `ptsToUninit sp 32`, `SpqrRawParamsOwn`, `ptsTo (sp + 0x70) rk`, and `ChainKeyAt`
  refine reaches_forget_ptsTo (rb0.sp - 768#64) 32
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_split_uninit ((rb0.sp - 768#64) + 316#64) 4 64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mat_uninit ((rb0.sp - 768#64) + 316#64) 4
    (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_
  rw [ite_selfSess_maxJump _ _ selfSess (by decide) (by decide),
      leBytes128_pair_of_len32 hrk32,
      leBytes128_pair_of_len32 hck32,
      leBytes128_pair_of_len32 hpqr32]
  have hj_ck :
      (ptsTo ((rb0.sp - 768#64) + 144#64) .full (keyToBytes32 ck.key) ∗
        ptsTo ((rb0.sp - 768#64) + 176#64) .full (leBytes32 ck.index)) ⊢
      ChainKeyAt ((rb0.sp - 768#64) + 144#64) .full ck := by
    dsimp only [ChainKeyAt, ptsToU32]
    rw [pure_eq_emp (by bv_omega : ((rb0.sp - 768#64) + 144#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
        show ((rb0.sp - 768#64) + 144#64) + 0x20#64 = (rb0.sp - 768#64) + 176#64 by bv_omega]
    sep_perm
  sep_rw [hj_ck]
  have hpack_p := pack_spqr_params ((rb0.sp - 768#64) + 280#64) ((rb0.sp - 768#64) + 192#64)
    pqrKey padSpqr (if selfSess then 0xffffffff#32 else 25000#32)
    (by bv_omega) hpadSpqr (by bv_omega) (by bv_omega) hpqr32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_p
  refine Reaches.mono_pre (by sep_rw [hpack_p]; exact Entails.rfl) ?_
  -- Call `spqr::initial_state`
  have hspqr_call := hspqr.spqr_initial_state_b2a_ok
    ((rb0.sp - 768#64) + 280#64) ((rb0.sp - 768#64) + 192#64) (rb0.sp - 768#64)
    .full .full selfSess pqrKey pa1 sa1
  have hp_al : ((rb0.sp - 768#64) + 280#64).toNat % 8 = 0 := by bv_omega
  have hs_al : (rb0.sp - 768#64).toNat % 8 = 0 := by bv_omega
  have hs_32 : (rb0.sp - 768#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp_spqr : 1572864 ≤ pa1 ∧ 384 ≤ sa1 := ⟨by omega, by omega⟩
  sym_bind_regs rbPreSpqr
  have hsimd_pre : SimdCsEq rb0 rbPreSpqr := simdCsEq_v8_15 hsimd0
  sym_call hspqr_call
  have hsimd_post := simdCsEq_trans_csp hsimd_pre ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  -- Step `ldr x8, [sp]; cmp x8, #1; b.ne +0x16c` (skipping dead `format_inner` path)
  dsimp only [ptsToU64]
  sym_steps to 0x16c
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Reclaim temporary spills in `[sp + 32 .. sp + 112]` and merge `[sp + 320 .. sp + 672]`
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 32#64) 32
    (by sep_frame; exact Entails.rfl) hpqr32 ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 64#64) 32
    (by sep_frame; exact Entails.rfl) hck32 ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 96#64) 4
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 32#64) 32 32 64 rfl
    (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 32#64) 64 4 68 rfl
    (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 32#64) 68 12 80 rfl
    (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' ((rb0.sp - 768#64) + 320#64) 64 288 352 rfl
    (by try simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs r16c
  let FrameTail : SepProp :=
    DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
    KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
    KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
    ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
    OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
    ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
    ptsTo (paramsPtr + 0x12a#64) dqP pad6 ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs
  refine Reaches.mono_post (fun pc' => ?_)
    (init_bob_ok_tail (R := FrameTail) (r16c := r16c)
      m rb0 sretPtr paramsPtr ourRatchetKpPtr dqP dqRkp
      ourIk theirIk theirEk rk pqrKey (spqrInitB2A selfSess pqrKey) ck
      selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed pa2 sa2 subStack
      hpl rt hcore hsess hrat hdrop hrt hm
      hsp0 hsp_bound hsn_tail hsretAl hsret344 hrk32 hpqr32
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [FrameTail, ptsToU64, ptsToU8]; sep_perm)
      rfl rfl rfl rfl rfl rfl
      (simdCsEq_v8_15 hsimd_post))
  refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
  refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
  refine Carbon.sepExists_mono fun pa => Carbon.sepExists_mono fun sa => ?_
  have hpack_rp :
      (IdentityKeyAt paramsPtr dqP ourIk ∗
        DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
        KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
        IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
        PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
        KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
        ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
        OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
        ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
        ptsTo (paramsPtr + 0x12a#64) dqP pad6) ⊢
      RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess := by
    dsimp only [RecipientParamsOwn, IdentityKeyPairAt]
    refine Entails.trans ?_ (sepExists_intro _ pad6)
    rw [pure_eq_emp ⟨hp304, hpad6⟩, emp_sepConj, pure_eq_emp hpair64, emp_sepConj]
    sep_perm
  have hreord :
      (⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        SessionStructureResultOwn m.Block sretPtr .full
          (.ok
            { protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey) with
              senderChain := some
                { senderRatchetKey := ourRatchetKp.publicKey.serialize
                  senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
                  messageKeys := []
                  chainKey := some (.ofChainKey ck) } }) ∗
        IdentityKeyAt paramsPtr dqP ourIk ∗
        IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
        PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa sa ∗ FrameTail) ⊢
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        SessionStructureResultOwn m.Block sretPtr .full
          (.ok
            { protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey) with
              senderChain := some
                { senderRatchetKey := ourRatchetKp.publicKey.serialize
                  senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
                  messageKeys := []
                  chainKey := some (.ofChainKey ck) } }) ∗
        (IdentityKeyAt paramsPtr dqP ourIk ∗
          DefsLayout.PrivateKeyAt (paramsPtr + 32#64) dqP ourIdSk ∗
          KeyPairAt (paramsPtr + 0x40#64) dqP ourSpkKp ∗
          IdentityKeyAt (paramsPtr + 0x80#64) dqP theirIk ∗
          PublicKeyAt (paramsPtr + 0xa0#64) dqP theirEk ∗
          KemKeyPairOwn m.Block (paramsPtr + 0xc0#64) dqP kpkPub kpkSec ∗
          ptsToU64 (paramsPtr + 0xe0#64) dqP ctBoxPtr ∗
          OptKeyPairAt (paramsPtr + 0xe8#64) dqP ourOpkKp ∗
          ptsToU8 (paramsPtr + 0x129#64) dqP (if selfSess then 1#8 else 0#8) ∗
          ptsTo (paramsPtr + 0x12a#64) dqP pad6) ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap pa sa := by
    dsimp only [FrameTail]
    sep_perm
  refine Entails.trans hreord ?_
  sep_rw [hpack_rp]
  dsimp only [RecipientParamsOwn, IdentityKeyPairAt, ptsToU64, ptsToU32, ptsToU8]
  sep_perm

/-! ## 2. Top-Level Deliverables: `initialize_bob_session_ok` & `initialize_bob_session_stuck` -/

set_option maxHeartbeats 400000 in
/-- Symbol-addressed `AbiCallOk` contract for `ratchet::initialize_bob_session` (`P123`),
`rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`. -/
theorem initialize_bob_session_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
        (pqxdhBobEval F kyberDecaps spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold initializeBobSessionSym
  rw [hpl.sym_50]
  let subStack := Nat.max acceptStackNeed (initBobPostAcceptSubStack m)
  refine AbiCallOk.conseq
    (spec := initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
      (pqxdhBobEval F kyberDecaps spqrInitB2A)
      sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp
      physAvail slotsAvail physNeed slotsNeed (768 + subStack))
    hsn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hv34 := hpl.no_veneers initializeBobSessionAtom.id 0x34
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [initializeBobSessionSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hsretAl, hsret344, hterm, hpAvail, hsAvail⟩ => ?_
  subst hx8 hx0 hx1
  sym_stack_alloc 768
  have hsp_bound : 768 ≤ rb0.sp.toNat := by omega
  have hsp_lt := rb0.sp.isLt
  sym_steps to 0x34
  simp only [BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]
  have hsub96 : rb0.sp - 96#64 = (rb0.sp - 768#64) + 672#64 := by bv_omega
  rw [hsub96]
  refine reaches_split_uninit (rb0.sp - 768#64) 280 392 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit ((rb0.sp - 768#64) + 280#64) 104 288 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hacc := haccept_ok ((rb0.sp - 768#64) + 280#64)
  have hacc_al : ((rb0.sp - 768#64) + 280#64).toNat % 8 = 0 := by bv_omega
  have hacc_104 : ((rb0.sp - 768#64) + 280#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hacc_sn : acceptStackNeed ≤ subStack := by
    dsimp only [subStack]; simp only [Nat.max_eq_max]; omega
  have hacc_pa : acceptPhysNeed ≤ physAvail ∧ acceptSlotsNeed ≤ slotsAvail := ⟨by omega, by omega⟩
  sym_call hacc
  have hsimd1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sym_bind_regs r38
  have hpack_saved :
      (ptsTo ((rb0.sp - 768#64) + 672#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 768#64) + 688#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 768#64) + 704#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 768#64) + 720#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 768#64) + 736#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 768#64) + 752#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      BobSavedRegs (rb0.sp - 768#64) rb0 := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_saved]; exact Entails.rfl) ?_
  simp only [Nat.add_sub_cancel_left, BitVec.add_assoc, BitVec.reduceAdd]
  unfold pqxdhBobEval
  cases hacc_eval :
      pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | error err =>
    let FrameErr : SepProp :=
      RecipientParamsOwn m.Block rb0.x0 ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
      KeyPairAt rb0.x1 dqRkp ourRatchetKp ∗
      m.Heap pa1 sa1
    refine Reaches.mono_post (fun pc' => ?_)
      (init_bob_err_branch_ok (R := FrameErr) (r38 := r38)
        m.Block rb0 rb0.x8 err subStack hrat hsp0 hsp_bound hsret344
        (by dsimp only [FrameErr]; sep_perm)
        rfl rfl rfl (simdCsEq_v8_15 hsimd1))
    refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa1)
    refine Entails.trans ?_ (sepExists_intro _ sa1)
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]
    dsimp only [FrameErr]
    sep_perm
  | ok keys =>
    rcases keys with ⟨rk, ck, pqrKey⟩
    have hsub_right : initBobPostAcceptSubStack m ≤ subStack := by
      dsimp only [subStack]; simp only [Nat.max_eq_max]; omega
    exact init_bob_ok_branch (r38 := r38) spqrInitB2A m rb0
      rb0.x8 rb0.x0 ctBoxPtr rb0.x1 dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp rk pqrKey ck
      physAvail slotsAvail physNeed slotsNeed pa1 sa1 subStack
      hpl rt hcore hsess hrat hdrop hrt hm hspqr
      hsp0 hsp_bound hsub_right hsretAl hsret344
      (by omega) (by omega) (by omega) (by omega)
      (by sep_perm)
      rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd1)

/-- Alias following the `*_sym_ok` naming convention across `Protocol/*`. -/
theorem initialize_bob_session_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (m : MallocngIface onExit pl)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A)
    (haccept_ok : ∀ sretAccPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr pqxdhAcceptSym) ctx
        (pqxdhAcceptSpec F kyberDecaps m.Heap m.Block sretAccPtr paramsPtr ctBoxPtr dqP dqCt
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess
          physAvail slotsAvail acceptPhysNeed acceptSlotsNeed acceptStackNeed))
    (hpn : acceptPhysNeed + initBobPostAcceptPhysNeed ≤ physNeed := by omega)
    (hsln : acceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ slotsNeed := by omega)
    (hsn : 768 + Nat.max acceptStackNeed (initBobPostAcceptSubStack m) ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
      (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
        (pqxdhBobEval F kyberDecaps spqrInitB2A)
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  initialize_bob_session_ok F kyberDecaps spqrInitB2A m
    sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
    ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
    ourOpkKp selfSess ourRatchetKp
    physAvail slotsAvail physNeed slotsNeed stackNeed
    acceptPhysNeed acceptSlotsNeed acceptStackNeed
    hpl rt hcore hsess hrat hdrop hrt hm hspqr haccept_ok hpn hsln hsn

/-- Symbol-addressed `SampleNttStuckPost` divergence propagation for `initialize_bob_session`
matching `Cli.ExtDepsProtocol.initialize_bob_session_stuck` when
`pqxdhBobPreDecapsOk ... = true` and `¬ Kyber1024DecapsTerminates kpkSec`. -/
theorem initialize_bob_session_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (acceptPhysNeed acceptSlotsNeed acceptStackNeed : Nat)
    (callPhys callSlots callStack : Nat)
    (hpn : acceptPhysNeed ≤ callPhys := by omega)
    (hsln : acceptSlotsNeed ≤ callSlots := by omega)
    (hsn : 768 + acceptStackNeed ≤ callStack := by omega)
    (rb : MachineRegs)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail cap : Nat)
    (haccept_stuck :
      ∀ (rbAcc : MachineRegs) (sretAccPtr : BitVec 64) (capAcc : Nat),
        rbAcc.sp.toNat % 16 = 0 → acceptStackNeed ≤ capAcc →
        rbAcc.x8 = sretAccPtr → rbAcc.x0 = paramsPtr →
        sretAccPtr.toNat % 8 = 0 → sretAccPtr.toNat + 104 ≤ 2 ^ 64 →
        pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        ¬ Kyber1024DecapsTerminates kpkSec →
        acceptPhysNeed ≤ physAvail → acceptSlotsNeed ≤ slotsAvail →
        Reaches onExit (pl.symAddr pqxdhAcceptSym)
          (ctx ∗ regsOwn rbAcc ∗ StackBelow rbAcc.sp capAcc ∗
            ptsToUninit sretAccPtr 104 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            m.Heap physAvail slotsAvail)
          (SampleNttStuckPost pl))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = paramsPtr) (hx1 : rb.x1 = ourRatchetKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true)
    (hdiv : ¬ Kyber1024DecapsTerminates kpkSec)
    (hpa : callPhys ≤ physAvail) (hsa : callSlots ≤ slotsAvail) :
    Reaches onExit (pl.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
          ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
        RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
        m.Heap physAvail slotsAvail)
      (SampleNttStuckPost pl) := by
  unfold initializeBobSessionSym
  rw [hpl.sym_50]
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have _ := hsretAl; have _ := hsret344; have _ := hx8; have _ := hx1
  have h768_cap : 768 ≤ cap := by omega
  sym_stack_alloc 768
  have hsp_bound : 768 ≤ rb.sp.toNat := by omega
  have hsp_lt := rb.sp.isLt
  sym_steps to 0x34
  simp only [BitVec.sub_sub, BitVec.add_assoc, BitVec.reduceAdd]
  have hsub96 : rb.sp - 96#64 = (rb.sp - 768#64) + 672#64 := by bv_omega
  rw [hsub96]
  refine reaches_split_uninit (rb.sp - 768#64) 280 392 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit ((rb.sp - 768#64) + 280#64) 104 288 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCall
  let sretAccPtr := (rb.sp - 768#64) + 280#64
  let FrameStuck : SepProp :=
    ptsToUninit (rb.sp - 768#64) 280 ∗
    ptsToUninit (((rb.sp - 768#64) + 280#64) + 104#64) 288 ∗
    ptsTo ((rb.sp - 768#64) + 672#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo ((rb.sp - 768#64) + 688#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
    ptsTo ((rb.sp - 768#64) + 704#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
    ptsTo ((rb.sp - 768#64) + 720#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((rb.sp - 768#64) + 736#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo ((rb.sp - 768#64) + 752#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit sretPtr 344 ∗
    KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp
  let CallRest : SepProp :=
    StackBelow (rb.sp - 768#64) (cap - 768) ∗
    ptsToUninit sretAccPtr 104 ∗
    RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
    m.Heap physAvail slotsAvail ∗ FrameStuck
  change Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) _ _
  refine Reaches.mono_pre (by dsimp only [CallRest, FrameStuck, sretAccPtr]; sep_perm)
    (step_atom_call26_enter (R := CallRest) (rb := rbCall)
      (atom := initializeBobSessionAtom) (off := 0x34)
      (r := { offset := 0x34, kind := .call26,
              target := .sym pqxdhAcceptSym false, addend := 0 })
      hcode (by decide) rfl rfl rfl
      (hpl.no_veneers initializeBobSessionAtom.id 0x34) (by decide) (by decide) ?_)
  have htb : pl.targetBase (.sym pqxdhAcceptSym false) = pl.symAddr pqxdhAcceptSym := rfl
  rw [htb]
  let rbAcc : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr initializeBobSessionAtom.id + BitVec.ofNat 64 0x34) + 4#64 }
  have hspAcc_eq : rbAcc.sp = rb.sp - 768#64 := rfl
  have hspAcc_al : rbAcc.sp.toNat % 16 = 0 := by rw [hspAcc_eq]; bv_omega
  have hx8Acc : rbAcc.x8 = sretAccPtr := rfl
  have hx0Acc : rbAcc.x0 = paramsPtr := by dsimp [rbAcc, rbCall]; exact hx0
  have hsretAcc_al : sretAccPtr.toNat % 8 = 0 := by dsimp [sretAccPtr]; bv_omega
  have hsretAcc_104 : sretAccPtr.toNat + 104 ≤ 2 ^ 64 := by dsimp [sretAccPtr]; bv_omega
  have hstuck := haccept_stuck rbAcc sretAccPtr (cap - 768)
    hspAcc_al (by omega) hx8Acc hx0Acc hsretAcc_al hsretAcc_104
    hpre_ok hdiv (by omega) (by omega)
  refine Reaches.mono_pre ?_
    (Reaches.mono_post (sampleNttStuckPost_absorb_frame pl FrameStuck)
      (Reaches.frame FrameStuck hstuck))
  dsimp only [rbAcc, CallRest]
  sep_perm

end LibsignalBinary.Proofs.Protocol.Pqxdh4
