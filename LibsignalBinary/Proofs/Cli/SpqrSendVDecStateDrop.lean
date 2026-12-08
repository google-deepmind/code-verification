/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase

/-!
# VDec Proof of Inlined `PqRatchetState` Drop & Send Result Packing (`Cli.SpqrSendVDecStateDrop`)

Proves `B186..B310` + `B97..B98` of `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`:
packs `Result<Send, Error>::Ok` into `sretPtr`, drops the old `Option<VersionNegotiation>`,
and runs the full inlined `drop_in_place<PqRatchetState>` (all 12 `V1State` variants including
the 6 `PolynomialDecoder` `Vec<Vec<u8>>` drop loops) down to `B99`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Send ChainPB PqRatchetState V1State ProtoAuthenticator PolynomialDecoder
  PolynomialEncoder pbToProtoPolyDecoder
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn SpqrOptByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyDecoderOwn
  ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec dropGlueFixedSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId CalleeEnv IRReaches Val)

/-! ## 1. Pure Uninit-Forgetting & Shared `Vec` / `PolyDecoder` / `Auth` Drop Helpers -/

private theorem ptsTo_full_to_uninit_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  rw [← hlen]; exact ptsTo_uninit_of_full p bs

private theorem ptsToU64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; simpa [leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem ptsToU32_to_uninit (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; simpa [leBytes32] using ptsTo_uninit_of_full p (leBytes32 v)

private theorem ptsToU8_to_uninit (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; simpa using ptsTo_uninit_of_full p [v]

private theorem byteVec_buf_to_uninit (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  have h1 := ptsTo_uninit_of_full ptr bs
  have h2 : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
      ptsToUninit ptr cap := by
    have := @ptsToUninit_add ptr bs.length (cap - bs.length) (by omega)
    rw [Nat.add_sub_of_le hle] at this; exact this.symm
  exact Entails.trans (sepConj_mono_left _ h1)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (Entails.of_eq h2)))

private theorem uninit_pair (p : BitVec 64) (n k : Nat) (h : n + k ≤ 2 ^ 64) :
    (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) k) = ptsToUninit p (n + k) :=
  (@ptsToUninit_add p n k h).symm

private theorem optNiche_to_uninit (p v : BitVec 64) (tail : List (BitVec 8)) (sz : Nat)
    (hlen : tail.length = sz) (h : 8 + sz ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p (8 + sz) := by
  have h1 := ptsToU64_to_uninit p v
  have h2 := ptsTo_full_to_uninit_len (p + 8#64) tail sz hlen
  exact Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (Entails.of_eq (uninit_pair p 8 sz h))))

private theorem vecHdr_to_uninit (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  have h1 := ptsToU64_to_uninit p c
  have h2 := ptsToU64_to_uninit (p + 8#64) ptr
  have h3 := ptsToU64_to_uninit (p + 16#64) l
  have h12 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 := uninit_pair p 8 8 (by omega)
  have h123 : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) = ptsToUninit p 24 := uninit_pair p 16 8 (by omega)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
  rw [← sepConj_assoc, h12, h123]; exact Entails.rfl

private theorem polyDecFields_to_uninit (p : BitVec 64) (ptsN polys : BitVec 32) (ic : BitVec 8)
    (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (ptsToUninit p 24 ∗ ptsToU32 (p + 0x18#64) .full ptsN ∗ ptsToU32 (p + 0x1c#64) .full polys ∗
      ptsToU8 (p + 0x20#64) .full ic ∗ ptsTo (p + 0x21#64) .full pad) ⊢ |==> ptsToUninit p 0x28 := by
  have h1 := ptsToU32_to_uninit (p + 0x18#64) ptsN
  have h2 := ptsToU32_to_uninit (p + 0x1c#64) polys
  have h3 := ptsToU8_to_uninit (p + 0x20#64) ic
  have h4 := ptsTo_full_to_uninit_len (p + 0x21#64) pad 7 hpad
  have hm1 : (ptsToUninit (p + 0x18#64) 4 ∗ ptsToUninit (p + 0x1c#64) 4) = ptsToUninit (p + 0x18#64) 8 := by
    have := uninit_pair (p + 0x18#64) 4 4 (by omega); simpa [BitVec.add_assoc] using this
  have hm2 : (ptsToUninit (p + 0x20#64) 1 ∗ ptsToUninit (p + 0x21#64) 7) = ptsToUninit (p + 0x20#64) 8 := by
    have := uninit_pair (p + 0x20#64) 1 7 (by omega); simpa [BitVec.add_assoc] using this
  have hm3 : (ptsToUninit (p + 0x18#64) 8 ∗ ptsToUninit (p + 0x20#64) 8) = ptsToUninit (p + 0x18#64) 16 := by
    have := uninit_pair (p + 0x18#64) 8 8 (by omega); simpa [BitVec.add_assoc] using this
  have hm4 : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 16) = ptsToUninit p 0x28 :=
    uninit_pair p 24 16 (by omega)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 h4)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
  rw [hm2, ← sepConj_assoc (ptsToUninit (p + 0x18#64) 4), hm1, hm3, hm4]; exact Entails.rfl

private theorem optChainParams_to_uninit (p : BitVec 64) (opt : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB) :
    SpqrSendDefs.OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    unfold SpqrSendDefs.OptChainParamsPBOwn
    refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h1 := ptsToU32_to_uninit p 0#32
    have h2 := ptsTo_full_to_uninit_len (p + 4#64) t 8 ht
    exact Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono (Entails.of_eq (uninit_pair p 4 8 (by omega)))))
  | some cp =>
    unfold SpqrSendDefs.OptChainParamsPBOwn
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 := ptsToU32_to_uninit p 1#32
    have h2 := ptsToU32_to_uninit (p + 4#64) cp.maxJump
    have h3 := ptsToU32_to_uninit (p + 8#64) cp.maxOooKeys
    have hm1 : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) = ptsToUninit p 8 := uninit_pair p 4 4 (by omega)
    have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 4) = ptsToUninit p 12 := uninit_pair p 8 4 (by omega)
    refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
    refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
    rw [← sepConj_assoc, hm1, hm2]; exact Entails.rfl

private theorem cap_mul24_bv (cap : Nat) (_hcap : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3 = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem b98_dealloc_to_b99 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (ptr : BitVec 64) (req : Nat) (x2 x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hptr : ptr ≠ 0#64)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 98
      [.i64 ptr, .i64 (BitVec.ofNat 64 req), .i64 x2, .i64 x23]
      (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
  · ir_steps; exact hk
  · exact ⟨ptr, req, pa, sa, rfl⟩

theorem b97_dealloc_to_b99 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (ptr : BitVec 64) (req : Nat) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hptr : ptr ≠ 0#64)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 97
      [.i64 ptr, .i64 (BitVec.ofNat 64 req), .i64 x23]
      (ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  exact b98_dealloc_to_b99 pl m F K B abortPre callocStack ab retQ ptr req _ x23 pa sa R hptr hk

private theorem b289_dealloc_nested_to_b99 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (cap : Nat) (bufPtr x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hcap : cap * 24 < 2 ^ 63) (hptr : bufPtr ≠ 0#64)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 289
      [.i64 (BitVec.ofNat 64 cap), .i64 x23, .i64 bufPtr]
      ((if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_branch_bv hbr
  · have hcz : cap = 0 := by
      have : (BitVec.ofNat 64 cap).toNat = 0 := by rw [of_decide_eq_true hbr]; rfl
      rw [BitVec.toNat_ofNat] at this; omega
    subst hcz; simp only [ite_true]
    exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  · have hcnz : cap ≠ 0 := by intro h; subst h; simp at hbr
    simp only [hcnz, ite_false]
    ir_enter
    rw [cap_mul24_bv cap hcap]
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (b98_dealloc_to_b99 pl m F K B abortPre callocStack ab retQ bufPtr (cap * 24) _ x23 pa sa R hptr hk)

private theorem spqrByteVecOwn_unfold (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap))) := by
  unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own; simp only [ite_true]

private theorem cliSpqrSendCallees_symAddr_62 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCallees pl m F K B abortPre callocStack).symAddr 62 = pl.atomAddr spqrSendCoinsJtAtom.id := by
  simp [cliSpqrSendCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, spqrSendCoinsJtAtom]; rfl

private theorem xor_msb_ge_of_lt (n : Nat) (hn : n < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64 < 0xb#64) := by
  intro hlt
  have h1 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have hbit : n.testBit 63 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; rfl
    simp [hbit]
  have h2 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < 11 := by
    simpa [BitVec.lt_def] using hlt
  have h3 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  rw [h1] at h3; contradiction

private theorem cc_xor_msb_false (n : Nat) (hn : n < 2 ^ 63) :
    ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64) 0xb#64) = false := by
  rw [AtomSep.conditionHolds_CC_subPState]
  have hnot := xor_msb_ge_of_lt n hn
  have hle : ¬ ((BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < (0xb#64 : BitVec 64).toNat) := by
    intro h; exact hnot (BitVec.lt_def.mpr h)
  exact decide_eq_false hle

private theorem byteVecSlice_cons_eq (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (x : List (BitVec 8)) (xs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn block base .full (x :: xs) =
      (SpqrByteVecOwn block base .full x ∗ SpqrByteVecSliceOwn block (base + 24#64) .full xs) := rfl

/-! ## 2. Six `PolynomialDecoder` Drop Loops (`B225`, `B231`, `B245`, `B251`, `B269`, `B283`) -/

/-- Prove the tail of dropping `OptPolyDecoderPBOwn m.Block slot .full opt` starting after any
leading `ir_enter` / `ir_call`s (right before the niche check of `opt`). -/
local macro "prove_drop_opt_polydec_tail" pl:ident m:ident F:ident K:ident B:ident abortPre:ident callocStack:ident ab:ident retQ:ident opt:term "," x23:ident pa:ident sa:ident R:term "," hk:ident slot:term "," bHead:term : tactic =>
  `(tactic| (
    cases $opt:term with
    | none =>
      dsimp only [OptPolyDecoderPBOwn]
      ir_exists tail; ir_pure_left ⟨_, htl⟩
      ir_steps; ir_branch_bv hbr
      · ir_sep_rw [optNiche_to_uninit $slot vecNoneNicheWord tail 32 htl (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
      · exfalso; simp [vecNoneNicheWord] at hbr
    | some pb =>
      dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
      ir_exists pad; ir_pure_left ⟨_, hpad⟩
      ir_exists cap; ir_exists bufPtr; ir_pure_left hnv
      ir_steps; ir_branch_bv hbr
      · exfalso; have : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by have := hnv.2.2.1; bv_omega
        exact this (by simpa using hbr)
      · ir_enter; ir_steps; ir_branch_bv hlen0
        · ir_sep_rw [vecHdr_to_uninit $slot (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 (pbToProtoPolyDecoder pb).pts.length)]
          ir_sep_rw [polyDecFields_to_uninit $slot (pbToProtoPolyDecoder pb).ptsNeeded (pbToProtoPolyDecoder pb).polys (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) pad hpad]
          have hnil : (pbToProtoPolyDecoder pb).pts = [] := by
            have hlt : (pbToProtoPolyDecoder pb).pts.length < 2 ^ 64 := by
              have := hnv.2.1; have := hnv.2.2.1; omega
            cases h : (pbToProtoPolyDecoder pb).pts with
            | nil => rfl
            | cons hd tl =>
              have hlen_eq : (pbToProtoPolyDecoder pb).pts.length = (hd :: tl).length := by rw [h]
              have hzero : (BitVec.ofNat 64 (pbToProtoPolyDecoder pb).pts.length).toNat = 0 := by
                rw [of_decide_eq_true hlen0]; rfl
              rw [BitVec.toNat_ofNat] at hzero
              simp only [List.length_cons] at hlen_eq; omega
          rw [hnil]
          have htail : (if cap = 0 then emp else SpqrByteVecSliceOwn ($m).Block bufPtr .full [] ∗
              (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (0 * 24)) ((cap - 0) * 24) ∗ ($m).Block bufPtr (cap * 24) else emp)) =
              (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ ($m).Block bufPtr (cap * 24)) := by
            split <;> simp [SpqrByteVecSliceOwn, Protocol.DefsLayout.RustVecU8SliceOwn]
          ir_sep_rw [htail]
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (b289_dealloc_nested_to_b99 $pl $m $F $K $B $abortPre $callocStack $ab $retQ cap bufPtr $x23 $pa $sa
              (ptsToUninit $slot 0x28 ∗ $R) hnv.2.2.1 hnv.2.2.2.1
              (VDec.IR.IRReaches.conseq (by sep_perm) $hk))
        · ir_sep_rw [vecHdr_to_uninit $slot (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 (pbToProtoPolyDecoder pb).pts.length)]
          ir_sep_rw [polyDecFields_to_uninit $slot (pbToProtoPolyDecoder pb).ptsNeeded (pbToProtoPolyDecoder pb).polys (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) pad hpad]
          have hpos : (pbToProtoPolyDecoder pb).pts.length ≥ 1 := by
            cases h : (pbToProtoPolyDecoder pb).pts with
            | nil => rw [h] at hlen0; simp at hlen0
            | cons _ _ => simp
          have hcnz : cap ≠ 0 := by have := hnv.2.1; omega
          simp only [hcnz, ite_false, ite_true]
          ir_enter
          have hloop : ∀ (xs : List (List (BitVec 8))) (base cur : BitVec 64) (Rf : SepProp)
              (hcur : cur = base + 8#64) (hbnd : base.toNat + xs.length * 24 ≤ 2 ^ 64)
              (hrem : xs.length ≥ 1),
              (True → IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ 289
                [.i64 (BitVec.ofNat 64 cap), .i64 $x23, .i64 bufPtr]
                (ptsToUninit base (xs.length * 24) ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24)) ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24) ∗
                 ($m).Block bufPtr (cap * 24) ∗ ($m).Heap $pa $sa ∗ ptsToUninit $slot 0x28 ∗ Rf)) →
              IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bHead
                [.i64 cur, .i64 (BitVec.ofNat 64 xs.length), .i64 (BitVec.ofNat 64 cap), .i64 $x23, .i64 bufPtr]
                (SpqrByteVecSliceOwn ($m).Block base .full xs ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24)) ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24) ∗
                 ($m).Block bufPtr (cap * 24) ∗ ($m).Heap $pa $sa ∗ ptsToUninit $slot 0x28 ∗ Rf) := by
            intro xs base cur Rf hcur hbnd hrem hdoneK
            induction xs generalizing base cur Rf with
            | nil => simp only [List.length_nil] at hrem; omega
            | cons x rest ih =>
              simp only [List.length_cons] at hrem
              ir_enter; ir_sep_rw [byteVecSlice_cons_eq]; ir_sep_rw [spqrByteVecOwn_unfold ($m).Block base x]
              ir_exists c0; ir_exists p0; ir_pure_left hc0
              have hcur_sub : cur + 0xfffffffffffffff8#64 = base := by bv_omega
              have hcur_p8 : base + 8#64 = cur := by bv_omega
              rw [hcur_sub]; ir_steps; ir_branch_bv hcz
              · have hc0z : c0 = 0 := by
                  have : (BitVec.ofNat 64 c0).toNat = 0 := by rw [of_decide_eq_true hcz]; rfl
                  rw [BitVec.toNat_ofNat] at this; omega
                subst hc0z; simp only [ite_true]
                ir_sep_rw [vecHdr_to_uninit base 0#64 p0 (BitVec.ofNat 64 x.length)]
                ir_enter; ir_steps; ir_branch_bv hdone
                · have hrest0 : rest = [] := by
                    cases rest with
                    | nil => rfl
                    | cons _ tl =>
                      simp only [List.length_cons] at hrem hbnd
                      have : BitVec.ofNat 64 (List.length tl + 1 + 1) ≠ 1#64 := by bv_omega
                      exact absurd (by simpa using hdone) this
                  subst hrest0; dsimp only [SpqrByteVecSliceOwn, Protocol.DefsLayout.RustVecU8SliceOwn]
                  exact VDec.IR.IRReaches.conseq (by sep_perm) (hdoneK trivial)
                · have hrest_pos : List.length rest ≥ 1 := by
                    cases rest with
                    | nil => simp at hdone
                    | cons _ _ => simp
                  have hrem' : (BitVec.ofNat 64 (List.length (x :: rest)) - 1#64) = BitVec.ofNat 64 (List.length rest) := by
                    simp only [List.length_cons]; bv_omega
                  rw [hrem']
                  refine VDec.IR.IRReaches.conseq (by sep_perm)
                    (ih (base + 24#64) (cur + 24#64) (ptsToUninit base 24 ∗ Rf) (by bv_omega)
                      (by simp only [List.length_cons] at hbnd; bv_omega) hrest_pos fun _ => ?_)
                  have hmerge : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (List.length rest * 24)) =
                      ptsToUninit base (List.length (x :: rest) * 24) := by
                    simpa [List.length_cons, Nat.add_mul, Nat.add_comm] using uninit_pair base 24 (List.length rest * 24) (by simp only [List.length_cons] at hbnd; omega)
                  exact VDec.IR.IRReaches.conseq (by sep_rw [hmerge]; sep_perm) (hdoneK trivial)
              · have hc0nz : c0 ≠ 0 := by intro h; subst h; simp at hcz
                simp only [hc0nz, ite_false]; ir_enter; rw [← hcur_p8]; ir_steps
                ir_sep_rw [byteVec_buf_to_uninit p0 x c0 hc0.2.1 (by omega)]
                ir_call (freeBlockNoRefundSpec ($m).Heap ($m).Block p0 c0 $pa $sa ($m).freeStackNeed)
                · ir_steps
                  ir_sep_rw [vecHdr_to_uninit base (BitVec.ofNat 64 c0) p0 (BitVec.ofNat 64 x.length)]
                  ir_enter; ir_steps; ir_branch_bv hdone
                  · have hrest0 : rest = [] := by
                      cases rest with
                      | nil => rfl
                      | cons _ tl =>
                        simp only [List.length_cons] at hrem hbnd
                        have : BitVec.ofNat 64 (List.length tl + 1 + 1) ≠ 1#64 := by bv_omega
                        exact absurd (by simpa using hdone) this
                    subst hrest0; dsimp only [SpqrByteVecSliceOwn, Protocol.DefsLayout.RustVecU8SliceOwn]
                    exact VDec.IR.IRReaches.conseq (by sep_perm) (hdoneK trivial)
                  · have hrest_pos : List.length rest ≥ 1 := by
                      cases rest with
                      | nil => simp at hdone
                      | cons _ _ => simp
                    have hrem' : (BitVec.ofNat 64 (List.length (x :: rest)) - 1#64) = BitVec.ofNat 64 (List.length rest) := by
                      simp only [List.length_cons]; bv_omega
                    rw [hrem', hcur_p8]
                    refine VDec.IR.IRReaches.conseq (by sep_perm)
                      (ih (base + 24#64) (cur + 24#64) (ptsToUninit base 24 ∗ Rf) (by bv_omega)
                        (by simp only [List.length_cons] at hbnd; bv_omega) hrest_pos fun _ => ?_)
                    have hmerge : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (List.length rest * 24)) =
                        ptsToUninit base (List.length (x :: rest) * 24) := by
                      simpa [List.length_cons, Nat.add_mul, Nat.add_comm] using uninit_pair base 24 (List.length rest * 24) (by simp only [List.length_cons] at hbnd; omega)
                    exact VDec.IR.IRReaches.conseq (by sep_rw [hmerge]; sep_perm) (hdoneK trivial)
                · exact ⟨p0, c0, $pa, $sa, rfl⟩
                · exact ⟨rfl, hc0.2.2.2.1⟩
          refine VDec.IR.IRReaches.conseq (by sep_perm) (hloop (pbToProtoPolyDecoder pb).pts bufPtr (bufPtr + 8#64) $R rfl
            (by have := hnv.2.1; have := hnv.2.2.2.2.2; omega) hpos fun _ => ?_)
          have hmerge : (ptsToUninit bufPtr ((pbToProtoPolyDecoder pb).pts.length * 24) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24)) ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24)) =
              ptsToUninit bufPtr (cap * 24) := by
            have := uninit_pair bufPtr ((pbToProtoPolyDecoder pb).pts.length * 24) ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24)
              (by have := hnv.2.1; have := hnv.2.2.1; omega)
            have hadd : (pbToProtoPolyDecoder pb).pts.length * 24 + (cap - (pbToProtoPolyDecoder pb).pts.length) * 24 = cap * 24 := by
              have := hnv.2.1; rw [← Nat.add_mul, Nat.add_sub_of_le this]
            rw [hadd] at this; exact this
          have hif : (ptsToUninit bufPtr (cap * 24) ∗ ($m).Block bufPtr (cap * 24)) =
              (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ ($m).Block bufPtr (cap * 24)) := by
            simp [hcnz]
          exact VDec.IR.IRReaches.conseq (by sep_rw [hmerge]; sep_rw [hif]; sep_perm)
            (b289_dealloc_nested_to_b99 $pl $m $F $K $B $abortPre $callocStack $ab $retQ cap bufPtr $x23 $pa $sa
              (ptsToUninit $slot 0x28 ∗ $R) hnv.2.2.1 hnv.2.2.2.1
              (VDec.IR.IRReaches.conseq (by sep_perm) $hk))
  ))

private theorem drop_polydec_b225 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (opt : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x1350#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 225 [.i64 x23]
      (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full opt ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ opt, x23 pa sa R, hk (ab 0 + 0x1350#64), 229

private theorem drop_polydec_b269 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (opt : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 269 [.i64 x23]
      (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full opt ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ opt, x23 pa sa R, hk (ab 0 + 0x12e8#64), 273

private theorem drop_polydec_b283 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (opt : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x1338#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 283 [.i64 x23]
      (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full opt ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ opt, x23 pa sa R, hk (ab 0 + 0x1338#64), 287

private theorem drop_b231_ct1_ack {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optCt1 : Option V1State.Unchunked.Ct1Sent) (opt : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1368#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 231 [.i64 x23]
      (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full optCt1 ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full opt ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x12e8#64) 0x80 (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full optCt1) pa sa (32 + m.freeStackNeed))
  · prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ opt, x23 pa sa (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ R), hk (ab 0 + 0x1368#64), 235
  · exact ⟨ab 0 + 0x12e8#64, optCt1, pa, sa, rfl⟩

private theorem drop_b245_header_sent {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optEnc : Option PolynomialEncoder) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ ptsToUninit (ab 0 + 0x1370#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 245 [.i64 x23]
      (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1338#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc) pa sa (64 + m.freeStackNeed))
  · prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ optDec, x23 pa sa (ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ R), hk (ab 0 + 0x1370#64), 249
  · exact ⟨ab 0 + 0x1338#64, optEnc, pa, sa, rfl⟩

private theorem drop_b251_ct1_sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optCt1 : Option V1State.Unchunked.Ct1Sent) (optEnc : Option PolynomialEncoder)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e0#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1360#64) 0x38 ∗ ptsToUninit (ab 0 + 0x1398#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 251 [.i64 x23]
      (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full optCt1 ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full optEnc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full optDec ∗ m.Heap pa sa ∗ R) := by
  ir_enter
  ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x12e0#64) 0x80 (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full optCt1) pa sa (32 + m.freeStackNeed))
  · ir_steps
    ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1360#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · prove_drop_opt_polydec_tail pl m F K B abortPre callocStack ab retQ optDec, x23 pa sa (ptsToUninit (ab 0 + 0x12e0#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1360#64) 0x38 ∗ R), hk (ab 0 + 0x1398#64), 255
    · exact ⟨ab 0 + 0x1360#64, optEnc, pa, sa, rfl⟩
    · rfl
  · exact ⟨ab 0 + 0x12e0#64, optCt1, pa, sa, rfl⟩

/-! ## 3. Straight-Line `Vec` / `Authenticator` Drop Macros (CPS-Joined, Zero Branch Blowup) -/

/-- Drop one `SpqrByteVecOwn` whose `cap` was ALREADY loaded and is tested by `.eqZero64` at the
current block terminator (calling `free` in the non-zero branch), joining at continuation `hk`. -/
local macro "step_drop_loaded_vec_k" m:ident pa:ident sa:ident slot:term "," bs:term "," cap:ident ptr:ident hc:ident hk:term : tactic =>
  `(tactic| (
    ir_branch_bv hcz
    · have hcz0 : $cap = 0 := by
        have : (BitVec.ofNat 64 $cap).toNat = 0 := by rw [of_decide_eq_true hcz]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      subst hcz0; simp only [ite_true]
      ir_sep_rw [vecHdr_to_uninit $slot 0#64 $ptr (BitVec.ofNat 64 ($bs).length)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
    · have hcnz : $cap ≠ 0 := by intro h; subst h; simp at hcz
      simp only [hcnz, ite_false]
      ir_enter; ir_steps
      ir_sep_rw [byteVec_buf_to_uninit $ptr $bs $cap ($hc).2.1 (by omega)]
      ir_call (freeBlockNoRefundSpec ($m).Heap ($m).Block $ptr $cap $pa $sa ($m).freeStackNeed)
      · ir_steps
        ir_sep_rw [vecHdr_to_uninit $slot (BitVec.ofNat 64 $cap) $ptr (BitVec.ofNat 64 ($bs).length)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
      · exact ⟨$ptr, $cap, $pa, $sa, rfl⟩
      · exact ⟨rfl, ($hc).2.2.2.1⟩
  ))

/-- Drop one `SpqrByteVecOwn` at `slot` starting from the block that loads `cap` and tests `.eqZero64`,
joining at continuation `hk`. -/
local macro "step_drop_vec_k" m:ident pa:ident sa:ident slot:term "," bs:term "," hk:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecOwn_unfold ($m).Block $slot $bs]
    ir_exists capV; ir_exists ptrV; ir_pure_left hcV
    ir_enter; ir_steps
    step_drop_loaded_vec_k $m $pa $sa $slot, $bs, capV ptrV hcV $hk
  ))

/-- Drop `OptProtoAuthenticatorOwn` at `slot` starting from the block loading `slot` (`+1 == 0`),
joining at `hkAfterAuth` (which expects `ptsToUninit slot 48`). Linear in branch count (`2 + 2 + 1 = 5`). -/
local macro "step_drop_opt_auth_k" pl:ident m:ident F:ident K:ident B:ident abortPre:ident callocStack:ident ab:ident retQ:ident pa:ident sa:ident slot:term "," optA:term "," bMac:term "," bNext:term "," macArgs:term "," Rrest:term "," hkAfterAuth:term : tactic =>
  `(tactic| (
    cases $optA:term with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]
      ir_exists tailA; ir_pure_left ⟨_, htA⟩
      ir_enter; ir_steps; ir_branch_bv hbrA
      · ir_sep_rw [optNiche_to_uninit $slot vecNoneNicheWord tailA 40 htA (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hkAfterAuth
      · exfalso; simp [vecNoneNicheWord] at hbrA
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      ir_pure_left _
      ir_sep_rw [spqrByteVecOwn_unfold ($m).Block $slot auth.rootKey]
      ir_exists capR; ir_exists ptrR; ir_pure_left hcR
      ir_enter; ir_steps; ir_branch_bv hbrA
      · exfalso; have : BitVec.ofNat 64 capR + 1#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
        exact this (by simpa using hbrA)
      · have hkMac : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bMac $macArgs
            (ptsToUninit $slot 24 ∗ SpqrByteVecOwn ($m).Block ($slot + 24#64) .full auth.macKey ∗ ($m).Heap $pa $sa ∗ $Rrest) := by
          have hkDone : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bNext $macArgs
              (ptsToUninit $slot 24 ∗ ptsToUninit ($slot + 24#64) 24 ∗ ($m).Heap $pa $sa ∗ $Rrest) := by
            ir_sep_rw [uninit_pair $slot 24 24 (by omega)]
            exact VDec.IR.IRReaches.conseq (by sep_perm) $hkAfterAuth
          step_drop_vec_k $m $pa $sa ($slot + 24#64), auth.macKey, hkDone
        ir_enter
        step_drop_loaded_vec_k $m $pa $sa $slot, auth.rootKey, capR ptrR hcR hkMac
  ))

/-- Prove Shape A (`OptUnchunked{NoHeaderReceived,Ct2Sent}PBOwn`, `0x38` B, niche `-2` at `slot`)
joining at `hk` (`B269` or `B297`). Linear (`2 + 2 + 1 = 5` branches). -/
local macro "prove_drop_uc_0vec" pl:ident m:ident F:ident K:ident B:ident abortPre:ident callocStack:ident ab:ident retQ:ident x23:ident pa:ident sa:ident R:term "," slot:term "," optU:term "," bMac:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| (
    cases $optU:term with
    | none =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, OptUnchunkedCt2SentPBOwn]
      ir_exists tailU; ir_pure_left ⟨_, htU⟩
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [optNiche_to_uninit $slot nicheMinus2Word tailU 48 htU (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
      · exfalso; simp [nicheMinus2Word] at hbrU
    | some u =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn,
                  OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
      ir_pure_left _
      cases hauth : u.auth with
      | none =>
        dsimp only [OptProtoAuthenticatorOwn]
        ir_exists tailA; ir_pure_left ⟨_, htA⟩
        ir_enter; ir_steps; ir_branch_bv hbrU
        · exfalso; simp [vecNoneNicheWord] at hbrU
        · ir_enter; ir_steps; ir_branch_bv hbrA
          · ir_sep_rw [optNiche_to_uninit $slot vecNoneNicheWord tailA 40 htA (by omega)]
            ir_sep_rw [ptsToU64_to_uninit ($slot + 0x30#64) u.epoch]
            ir_sep_rw [uninit_pair $slot 48 8 (by omega)]
            exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
          · exfalso; simp [vecNoneNicheWord] at hbrA
      | some auth =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        ir_pure_left _
        ir_sep_rw [spqrByteVecOwn_unfold ($m).Block $slot auth.rootKey]
        ir_exists capR; ir_exists ptrR; ir_pure_left hcR
        ir_enter; ir_steps; ir_branch_bv hbrU
        · exfalso; have : BitVec.ofNat 64 capR + 2#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
          exact this (by simpa using hbrU)
        · ir_enter; ir_steps; ir_branch_bv hbrA
          · exfalso; have : BitVec.ofNat 64 capR + 1#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
            exact this (by simpa using hbrA)
          · have hkMac : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bMac [.i64 $x23]
                (ptsToUninit $slot 24 ∗ SpqrByteVecOwn ($m).Block ($slot + 24#64) .full auth.macKey ∗
                 ptsToU64 ($slot + 0x30#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
              have hkDone : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bNext [.i64 $x23]
                  (ptsToUninit $slot 24 ∗ ptsToUninit ($slot + 24#64) 24 ∗ ptsToU64 ($slot + 0x30#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
                ir_sep_rw [uninit_pair $slot 24 24 (by omega)]
                ir_sep_rw [ptsToU64_to_uninit ($slot + 0x30#64) u.epoch]
                ir_sep_rw [uninit_pair $slot 48 8 (by omega)]
                exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
              step_drop_vec_k $m $pa $sa ($slot + 24#64), auth.macKey, hkDone
            ir_enter
            step_drop_loaded_vec_k $m $pa $sa $slot, auth.rootKey, capR ptrR hcR hkMac
  ))

/-- `B257..B262`: drops `OptUnchunkedKeysUnsampledPBOwn` @ `0x12e8` (tail-jumping to `B97` on last free). -/
private theorem drop_b257_keys_unsampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (opt : Option V1State.Unchunked.KeysUnsampled) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 257 [.i64 x23]
      (OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full opt ∗ m.Heap pa sa ∗ R) := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn]
    ir_exists tailU; ir_pure_left ⟨_, htU⟩
    ir_enter; ir_steps; ir_branch_bv hbrU
    · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x12e8#64) nicheMinus2Word tailU 48 htU (by omega)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [nicheMinus2Word] at hbrU
  | some u =>
    dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]
    ir_pure_left _
    cases hauth : u.auth with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]
      ir_exists tailA; ir_pure_left ⟨_, htA⟩
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; simp [vecNoneNicheWord] at hbrU
      · ir_enter; ir_branch_bv hbrA
        · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x12e8#64) vecNoneNicheWord tailA 40 htA (by omega)]
          ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x30#64) u.epoch]
          ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 48 8 (by omega)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk
        · exfalso; simp [vecNoneNicheWord] at hbrA
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      ir_pure_left _
      ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e8#64) auth.rootKey]
      ir_exists capR; ir_exists ptrR; ir_pure_left hcR
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; have : BitVec.ofNat 64 capR + 2#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
        exact this (by simpa using hbrU)
      · ir_enter; ir_branch_bv hbrA
        · exfalso; have : BitVec.ofNat 64 capR + 1#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
          exact this (by simpa using hbrA)
        · have hkMac : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 261 [.i64 x23]
              (ptsToUninit (ab 0 + 0x12e8#64) 24 ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 24#64) .full auth.macKey ∗
               ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch ∗ m.Heap pa sa ∗ R) := by
            ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e8#64 + 24#64) auth.macKey]
            ir_exists capM; ir_exists ptrM; ir_pure_left hcM
            ir_enter; ir_steps; ir_branch_bv hczM
            · have hcz0 : capM = 0 := by
                have : (BitVec.ofNat 64 capM).toNat = 0 := by rw [of_decide_eq_true hczM]; rfl
                rw [BitVec.toNat_ofNat] at this; omega
              subst hcz0; simp only [ite_true]
              ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x12e8#64 + 24#64) 0#64 ptrM (BitVec.ofNat 64 auth.macKey.length)]
              ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 24 24 (by omega)]
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x30#64) u.epoch]
              ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 48 8 (by omega)]
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk
            · have hcnz : capM ≠ 0 := by intro h; subst h; simp at hczM
              simp only [hcnz, ite_false]
              ir_enter; ir_steps
              ir_sep_rw [byteVec_buf_to_uninit ptrM auth.macKey capM hcM.2.1 (by omega)]
              ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x12e8#64 + 24#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 auth.macKey.length)]
              ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 24 24 (by omega)]
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x30#64) u.epoch]
              ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 48 8 (by omega)]
              exact VDec.IR.IRReaches.conseq (by sep_perm)
                (b97_dealloc_to_b99 pl m F K B abortPre callocStack ab retQ ptrM capM x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e8#64) 0x38 ∗ R) hcM.2.2.2.1
                  (VDec.IR.IRReaches.conseq (by sep_perm) hk))
          ir_enter
          step_drop_loaded_vec_k m pa sa (ab 0 + 0x12e8#64), auth.rootKey, capR ptrR hcR hkMac

private theorem drop_b263_no_hdr_recvd {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.NoHeaderReceived) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x28 ∗ ptsToUninit (ab 0 + 0x1310#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 263 [.i64 x23]
      (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optDec ∗
       OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full optU ∗ m.Heap pa sa ∗ R) := by
  have hk269 := drop_polydec_b269 pl m F K B abortPre callocStack ab retQ optDec x23 pa sa
    (ptsToUninit (ab 0 + 0x1310#64) 0x38 ∗ R) (VDec.IR.IRReaches.conseq (by sep_perm) hk)
  prove_drop_uc_0vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optDec ∗ R), (ab 0 + 0x1310#64), optU, 267, 269, hk269

private theorem drop_b291_ct2_sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optEnc : Option PolynomialEncoder) (optU : Option V1State.Unchunked.Ct2Sent)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x38 ∗ ptsToUninit (ab 0 + 0x1320#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 291 [.i64 x23]
      (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗
       OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full optU ∗ m.Heap pa sa ∗ R) := by
  have hk297 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 297 [.i64 x23]
      (ptsToUninit (ab 0 + 0x1320#64) 0x38 ∗ OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
    ir_enter
    ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x12e8#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exact ⟨ab 0 + 0x12e8#64, optEnc, pa, sa, rfl⟩
  prove_drop_uc_0vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗ R), (ab 0 + 0x1320#64), optU, 295, 297, hk297

/-- Shape B (`OptUnchunked{EkSent,HeaderReceived}PBOwn`, `0x50` B at `0x12e8`), linear (`5 + 2 = 7` branches). -/
local macro "prove_drop_uc_1vec" pl:ident m:ident F:ident K:ident B:ident abortPre:ident callocStack:ident ab:ident retQ:ident x23:ident pa:ident sa:ident R:term "," optU:term "," v0:ident bMac:term "," bV0:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| (
    cases $optU:term with
    | none =>
      dsimp only [OptUnchunkedEkSentPBOwn, OptUnchunkedHeaderReceivedPBOwn]
      ir_exists tailU; ir_pure_left ⟨_, htU⟩
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [optNiche_to_uninit ($ab 0 + 0x12e8#64) vecNoneNicheWord tailU 72 htU (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn,
                  OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
      ir_pure_left _
      ir_sep_rw [spqrByteVecOwn_unfold ($m).Block ($ab 0 + 0x12e8#64) u.$v0]
      ir_exists cap0; ir_exists ptr0; ir_pure_left hc0
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; have : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := by have := hc0.2.2.1; bv_omega
        exact this (by simpa using hbrU)
      · have hkV0 : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bV0
            [.i64 (BitVec.ofNat 64 cap0), .i64 $x23]
            (ptsToU64 ($ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 (u.$v0).length) ∗
             (if cap0 = 0 then emp else ptsTo ptr0 .full (u.$v0) ∗
               (ptsToUninit (ptr0 + BitVec.ofNat 64 (u.$v0).length) (cap0 - (u.$v0).length) ∗ ($m).Block ptr0 cap0)) ∗
             ptsToUninit ($ab 0 + 0x12e8#64 + 0x18#64) 48 ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
          have hkDone : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bNext [.i64 $x23]
              (ptsToUninit ($ab 0 + 0x12e8#64) 24 ∗ ptsToUninit ($ab 0 + 0x12e8#64 + 0x18#64) 48 ∗
               ptsToU64 ($ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
            ir_sep_rw [uninit_pair ($ab 0 + 0x12e8#64) 24 48 (by omega)]
            ir_sep_rw [ptsToU64_to_uninit ($ab 0 + 0x12e8#64 + 0x48#64) u.epoch]
            ir_sep_rw [uninit_pair ($ab 0 + 0x12e8#64) 72 8 (by omega)]
            exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
          ir_enter
          step_drop_loaded_vec_k $m $pa $sa ($ab 0 + 0x12e8#64), u.$v0, cap0 ptr0 hc0 hkDone
        step_drop_opt_auth_k $pl $m $F $K $B $abortPre $callocStack $ab $retQ $pa $sa ($ab 0 + 0x12e8#64 + 0x18#64), u.auth, $bMac, $bV0,
          [.i64 (BitVec.ofNat 64 cap0), .i64 $x23],
          (ptsToU64 ($ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 (u.$v0).length) ∗
           (if cap0 = 0 then emp else ptsTo ptr0 .full (u.$v0) ∗
             (ptsToUninit (ptr0 + BitVec.ofNat 64 (u.$v0).length) (cap0 - (u.$v0).length) ∗ ($m).Block ptr0 cap0)) ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch ∗ $R), hkV0
  ))

private theorem drop_b237_header_sent {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.EkSent) (optEnc : Option PolynomialEncoder)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ ptsToUninit (ab 0 + 0x1370#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 237 [.i64 x23]
      (OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ m.Heap pa sa ∗ R) := by
  have hk245 := drop_b245_header_sent pl m F K B abortPre callocStack ab retQ optEnc optDec x23 pa sa
    (ptsToUninit (ab 0 + 0x12e8#64) 0x50 ∗ R) (VDec.IR.IRReaches.conseq (by sep_perm) hk)
  prove_drop_uc_1vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗ OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ R),
    optU, dk 241, 243, 245, hk245

private theorem drop_b275_header_recvd {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.HeaderReceived) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x50 ∗ ptsToUninit (ab 0 + 0x1338#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 275 [.i64 x23]
      (OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full optDec ∗ m.Heap pa sa ∗ R) := by
  have hk283 := drop_polydec_b283 pl m F K B abortPre callocStack ab retQ optDec x23 pa sa
    (ptsToUninit (ab 0 + 0x12e8#64) 0x50 ∗ R) (VDec.IR.IRReaches.conseq (by sep_perm) hk)
  prove_drop_uc_1vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full optDec ∗ R),
    optU, hdr 279, 281, 283, hk283

/-- Shape C (`OptUnchunked{HeaderSent,EkSentCt1Received}PBOwn`, `0x68` B at `0x12e8`), linear (`5 + 2 + 2 = 9` branches). -/
local macro "prove_drop_uc_2vec" pl:ident m:ident F:ident K:ident B:ident abortPre:ident callocStack:ident ab:ident retQ:ident x23:ident pa:ident sa:ident R:term "," optU:term "," v0:ident v1:ident bMac:term "," bV0:term "," bV1:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| (
    cases $optU:term with
    | none =>
      dsimp only [OptUnchunkedHeaderSentPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn]
      ir_exists tailU; ir_pure_left ⟨_, htU⟩
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [optNiche_to_uninit ($ab 0 + 0x12e8#64) vecNoneNicheWord tailU 96 htU (by omega)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn,
                  OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      ir_pure_left _
      ir_sep_rw [spqrByteVecOwn_unfold ($m).Block ($ab 0 + 0x12e8#64) u.$v0]
      ir_exists cap0; ir_exists ptr0; ir_pure_left hc0
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; have : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := by have := hc0.2.2.1; bv_omega
        exact this (by simpa using hbrU)
      · have hkV1 : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bV1 [.i64 $x23]
            (ptsToUninit ($ab 0 + 0x12e8#64) 24 ∗ SpqrByteVecOwn ($m).Block ($ab 0 + 0x12e8#64 + 0x18#64) .full u.$v1 ∗
             ptsToUninit ($ab 0 + 0x12e8#64 + 0x30#64) 48 ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
          have hkDone : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bNext [.i64 $x23]
              (ptsToUninit ($ab 0 + 0x12e8#64) 24 ∗ ptsToUninit ($ab 0 + 0x12e8#64 + 0x18#64) 24 ∗
               ptsToUninit ($ab 0 + 0x12e8#64 + 0x30#64) 48 ∗
               ptsToU64 ($ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
            ir_sep_rw [uninit_pair ($ab 0 + 0x12e8#64) 24 24 (by omega)]
            ir_sep_rw [uninit_pair ($ab 0 + 0x12e8#64) 48 48 (by omega)]
            ir_sep_rw [ptsToU64_to_uninit ($ab 0 + 0x12e8#64 + 0x60#64) u.epoch]
            ir_sep_rw [uninit_pair ($ab 0 + 0x12e8#64) 96 8 (by omega)]
            exact VDec.IR.IRReaches.conseq (by sep_perm) $hk
          step_drop_vec_k $m $pa $sa ($ab 0 + 0x12e8#64 + 0x18#64), u.$v1, hkDone
        have hkV0 : IRReaches cliSpqrSendIR (cliSpqrSendCallees $pl $m $F $K $B $abortPre $callocStack) $ab $retQ $bV0
            [.i64 (BitVec.ofNat 64 cap0), .i64 $x23]
            (ptsToU64 ($ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 (u.$v0).length) ∗
             (if cap0 = 0 then emp else ptsTo ptr0 .full (u.$v0) ∗
               (ptsToUninit (ptr0 + BitVec.ofNat 64 (u.$v0).length) (cap0 - (u.$v0).length) ∗ ($m).Block ptr0 cap0)) ∗
             SpqrByteVecOwn ($m).Block ($ab 0 + 0x12e8#64 + 0x18#64) .full u.$v1 ∗
             ptsToUninit ($ab 0 + 0x12e8#64 + 0x30#64) 48 ∗
             ptsToU64 ($ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ ($m).Heap $pa $sa ∗ $R) := by
          ir_enter
          step_drop_loaded_vec_k $m $pa $sa ($ab 0 + 0x12e8#64), u.$v0, cap0 ptr0 hc0 hkV1
        step_drop_opt_auth_k $pl $m $F $K $B $abortPre $callocStack $ab $retQ $pa $sa ($ab 0 + 0x12e8#64 + 0x30#64), u.auth, $bMac, $bV0,
          [.i64 (BitVec.ofNat 64 cap0), .i64 $x23],
          (ptsToU64 ($ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 (u.$v0).length) ∗
           (if cap0 = 0 then emp else ptsTo ptr0 .full (u.$v0) ∗
             (ptsToUninit (ptr0 + BitVec.ofNat 64 (u.$v0).length) (cap0 - (u.$v0).length) ∗ ($m).Block ptr0 cap0)) ∗
           SpqrByteVecOwn ($m).Block ($ab 0 + 0x12e8#64 + 0x18#64) .full u.$v1 ∗
           ptsToU64 ($ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ $R), hkV0
  ))

private theorem drop_b199_keys_sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.HeaderSent) (optEnc : Option PolynomialEncoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ ptsToUninit (ab 0 + 0x1350#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 199 [.i64 x23]
      (OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
  have hk209 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 209 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
    ir_enter
    ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1350#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exact ⟨ab 0 + 0x1350#64, optEnc, pa, sa, rfl⟩
  prove_drop_uc_2vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ R),
    optU, ek dk 203, 205, 207, 209, hk209

private theorem drop_b199_ct1_recvd {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.EkSentCt1Received) (optEnc : Option PolynomialEncoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ ptsToUninit (ab 0 + 0x1350#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 199 [.i64 x23]
      (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
  have hk209 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 209 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
    ir_enter
    ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1350#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exact ⟨ab 0 + 0x1350#64, optEnc, pa, sa, rfl⟩
  prove_drop_uc_2vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ R),
    optU, dk ct1 203, 205, 207, 209, hk209

private theorem drop_b215_ek_sent_ct1_recvd {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.EkSentCt1Received) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ ptsToUninit (ab 0 + 0x1350#64) 0x28 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 215 [.i64 x23]
      (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full optDec ∗ m.Heap pa sa ∗ R) := by
  have hk225 := drop_polydec_b225 pl m F K B abortPre callocStack ab retQ optDec x23 pa sa
    (ptsToUninit (ab 0 + 0x12e8#64) 0x68 ∗ R) (VDec.IR.IRReaches.conseq (by sep_perm) hk)
  prove_drop_uc_2vec pl m F K B abortPre callocStack ab retQ x23 pa sa
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full optDec ∗ R),
    optU, dk ct1 219, 221, 223, 225, hk225

private theorem drop_b298_ek_recvd_ct1_sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optU : Option V1State.Unchunked.Ct1SentEkReceived) (optEnc : Option PolynomialEncoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1368#64) 0x38 ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 298 [.i64 x23]
      (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
  have hk310 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 310 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
    ir_enter
    ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1368#64) 0x38 (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exact ⟨ab 0 + 0x1368#64, optEnc, pa, sa, rfl⟩
  cases optU with
  | none =>
    dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
    ir_exists tailU; ir_pure_left ⟨_, htU⟩
    ir_enter; ir_steps; ir_branch_bv hbrU
    · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x12e8#64) vecNoneNicheWord tailU 120 htU (by omega)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk310
    · exfalso; simp [vecNoneNicheWord] at hbrU
  | some u =>
    dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
    ir_pure_left _
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e8#64) u.es]
    ir_exists cap0; ir_exists ptr0; ir_pure_left hc0
    ir_enter; ir_steps; ir_branch_bv hbrU
    · exfalso; have : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := by have := hc0.2.2.1; bv_omega
      exact this (by simpa using hbrU)
    · have hk308 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 308 [.i64 x23]
          (ptsToUninit (ab 0 + 0x12e8#64) 24 ∗ ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24 ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
           ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48 ∗
           ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
           OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
        have hkDone : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 310 [.i64 x23]
            (ptsToUninit (ab 0 + 0x12e8#64) 24 ∗ ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24 ∗
             ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 24 ∗ ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48 ∗
             ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
          ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 24 24 (by omega)]
          ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 48 24 (by omega)]
          ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 72 48 (by omega)]
          ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x78#64) u.epoch]
          ir_sep_rw [uninit_pair (ab 0 + 0x12e8#64) 120 8 (by omega)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk310
        step_drop_vec_k m pa sa (ab 0 + 0x12e8#64 + 0x30#64), u.ct1, hkDone
      have hk306 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 306 [.i64 x23]
          (ptsToUninit (ab 0 + 0x12e8#64) 24 ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
           ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48 ∗
           ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
           OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
        step_drop_vec_k m pa sa (ab 0 + 0x12e8#64 + 0x18#64), u.ek, hk308
      have hk304 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 304
          [.i64 (BitVec.ofNat 64 cap0), .i64 x23]
          (ptsToU64 (ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
           ptsToU64 (ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
           ptsToU64 (ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 u.es.length) ∗
           (if cap0 = 0 then emp else ptsTo ptr0 .full u.es ∗
             (ptsToUninit (ptr0 + BitVec.ofNat 64 u.es.length) (cap0 - u.es.length) ∗ m.Block ptr0 cap0)) ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
           ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48 ∗
           ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
           OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) := by
        ir_enter
        step_drop_loaded_vec_k m pa sa (ab 0 + 0x12e8#64), u.es, cap0 ptr0 hc0 hk306
      step_drop_opt_auth_k pl m F K B abortPre callocStack ab retQ pa sa (ab 0 + 0x12e8#64 + 0x48#64), u.auth, 302, 304,
        [.i64 (BitVec.ofNat 64 cap0), .i64 x23],
        (ptsToU64 (ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
         ptsToU64 (ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
         ptsToU64 (ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 u.es.length) ∗
         (if cap0 = 0 then emp else ptsTo ptr0 .full u.es ∗
           (ptsToUninit (ptr0 + BitVec.ofNat 64 u.es.length) (cap0 - u.es.length) ∗ m.Block ptr0 cap0)) ∗
         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
         ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ R), hk304

/-! ## 4. Top-Level `PqRatchetState` Drop (`B196..B198`, `B192..B195`) & `B186..B191` Packing -/

private theorem merge_uninit_tag_tail (p : BitVec 64) (bodySz tailSz : Nat)
    (h1 : 8 + bodySz ≤ 2 ^ 64) (h2 : 8 + bodySz + tailSz = 0xe0) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) bodySz ∗ ptsToUninit (p + BitVec.ofNat 64 (8 + bodySz)) tailSz) =
      ptsToUninit p 0xe0 := by
  have hm1 := uninit_pair p 8 bodySz h1
  have hm2 := uninit_pair p (8 + bodySz) tailSz (by omega)
  rw [← sepConj_assoc, hm1, hm2, h2]

private theorem merge_uninit_2 (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) = ptsToUninit p (a + b) :=
  uninit_pair p a b h

private theorem ptsTo_leBytes128_eq_u64_pair (p : BitVec 64) (v0 v1 : BitVec 64) :
    ptsTo p .full (Arm64.leBytes128 (v1 ++ v0)) =
      (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) := by
  unfold ptsToU64
  have hlen : BitVec.ofNat 64 (Arm64.leBytes64 v0).length = 8#64 := by simp [Arm64.leBytes64]
  rw [AtomSep.Pure.leBytes128_append v1 v0, AtomSep.ptsTo_append (by simp [Arm64.leBytes64]), hlen]

private theorem slt_one_of_lt63 {n : Nat} (hn : n < 2 ^ 63)
    (h : BitVec.slt (BitVec.ofNat 64 n) 1#64 = true) : n = 0 := by
  rw [BitVec.slt_eq_decide] at h
  have hlt : (BitVec.ofNat 64 n).toInt < (1#64 : BitVec 64).toInt := of_decide_eq_true h
  rw [BitVec.toInt_eq_toNat_cond] at hlt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at hlt
  have hmsb : 2 * n < 2 ^ 64 := by omega
  simp only [hmsb, ite_true] at hlt
  have h1 : (1#64 : BitVec 64).toInt = 1 := by decide
  omega

/-- Reduce `B198` jump-table index `if ConditionHolds .CC (subPState (tag ^^^ 2^63) 11) then ... else 7`
to a concrete offset, rewrite `symAddr 62`, load via `ir_step_slice`, and dispatch `ir_switch`. -/
local macro "step_b198_switch" tag:term "," idx:term "," key:term : tactic =>
  `(tactic| (
    have hidx : (if ConditionHolds CondCode.CC (AtomSep.subPState ($tag ^^^ 0x8000000000000000#64) 0xb#64) = true
        then $tag ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = $idx := by decide
    simp only [hidx]
    ir_enter; ir_steps
    rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
    ir_step_slice; ir_steps; ir_switch $key
  ))

/-- `B196..B198`: drops `OptPqRatchetInnerPBOwn` (`0xe0` B at `ab 0 + 0x12e0`), joining `B99`. -/
theorem b196_drop_v1_state_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqJt : Dfrac) (optInner : Option PqRatchetState.Inner)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x12e0#64) 0xe0 ∗ ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 196 [.i64 x23]
      (OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full optInner ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  have hjt_len : spqrSendCoinsJtAtom.bytes.length = 64 := by decide
  cases optInner with
  | none =>
    dsimp only [OptPqRatchetInnerPBOwn]
    ir_exists tail; ir_pure_left ⟨_, htl⟩
    ir_enter; ir_steps; ir_branch_bv hbr
    · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x12e0#64) nicheMinus3Word tail 216 htl (by omega)]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [nicheMinus3Word] at hbr
  | some inner =>
    cases inner with
    | v1 v1s =>
      dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
      cases hst : v1s.innerState with
      | none =>
        dsimp only []
        ir_exists tail; ir_pure_left ⟨_, htl⟩
        ir_enter; ir_steps; ir_branch_bv hbr
        · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x12e0#64) nicheMinus2Word tail 216 htl (by omega)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk
        · exfalso; simp [nicheMinus2Word] at hbr
      | some variant =>
        cases variant with
        | keysUnsampled v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000000#64, 0#64, 0xbb#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000000#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x40#64) tail 160 htl]
              dsimp only [ChunkedKeysUnsampledPBOwn]
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b257_keys_unsampled pl m F K B abortPre callocStack ab retQ v.uc x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0x40#64) 160 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0x38 160 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hm]; sep_perm) hk
        | keysSampled v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000001#64, 1#64, 0x0#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000001#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0xa8#64) tail 56 htl]
              dsimp only [ChunkedKeysSampledPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b199_keys_sampled pl m F K B abortPre callocStack ab retQ v.uc v.sendingHdr x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0xa8#64) 56 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x68 0x38 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0xa0 56 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | headerSent v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000002#64, 2#64, 0x7b#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000002#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0xb8#64) tail 40 htl]
              dsimp only [ChunkedHeaderSentPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b237_header_sent pl m F K B abortPre callocStack ab retQ v.uc v.sendingEk v.receivingCt1 x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0xb8#64) 40 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb1 := merge_uninit_2 (ab 0 + 0x12e8#64) 0x50 0x38 (by omega)
              have hmb2 := merge_uninit_2 (ab 0 + 0x12e8#64) 0x88 0x28 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0xb0 40 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb1]; sep_rw [hmb2]; sep_rw [hm]; sep_perm) hk
        | ct1Received v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000003#64, 3#64, 0x0#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000003#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0xa8#64) tail 56 htl]
              dsimp only [ChunkedCt1ReceivedPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b199_ct1_recvd pl m F K B abortPre callocStack ab retQ v.uc v.sendingEk x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0xa8#64) 56 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x68 0x38 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0xa0 56 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | ekSentCt1Received v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000004#64, 4#64, 0x3c#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000004#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x98#64) tail 72 htl]
              dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b215_ek_sent_ct1_recvd pl m F K B abortPre callocStack ab retQ v.uc v.receivingCt2 x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0x98#64) 72 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x68 0x28 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0x90 72 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | noHeaderReceived v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000005#64, 5#64, 0xc8#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000005#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x68#64) tail 120 htl]
              dsimp only [ChunkedNoHeaderReceivedPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b263_no_hdr_recvd pl m F K B abortPre callocStack ab retQ v.uc v.receivingHdr x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0x68#64) 120 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x28 0x38 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0x60 120 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | headerReceived v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000006#64, 6#64, 0xe7#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000006#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x80#64) tail 96 htl]
              dsimp only [ChunkedHeaderReceivedPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b275_header_recvd pl m F K B abortPre callocStack ab retQ v.uc v.receivingEk x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0x80#64) 96 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x50 0x28 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0x78 96 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | ct1Sampled v =>
          dsimp only [ChunkedCt1SampledPBOwn]; ir_pure_left _
          cases huc : v.uc with
          | none =>
            dsimp only [OptUnchunkedCt1SentPBOwn]
            ir_exists tail; ir_pure_left ⟨hbnd, htl⟩
            ir_enter; ir_steps; ir_branch_bv hbr1
            · exfalso; simp [vecNoneNicheWord] at hbr1
            · ir_enter; ir_branch_bv hbr2
              · exfalso; simp [vecNoneNicheWord] at hbr2
              · step_b198_switch vecNoneNicheWord, 7#64, 0xa4#64
                have hrepack : (ptsToU64 (ab 0 + 0x12e0#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0x12e0#64 + 8#64) .full tail) ⊢
                    OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full none := by
                  unfold OptUnchunkedCt1SentPBOwn
                  refine Entails.trans ?_ (sepExists_intro _ tail)
                  exact pure_sepConj_intro_left ⟨hbnd, htl⟩ Entails.rfl
                refine VDec.IR.IRReaches.conseq (by sep_rw [hrepack]; simp only [BitVec.add_assoc]; sep_perm)
                  (drop_b251_ct1_sampled pl m F K B abortPre callocStack ab retQ none v.sendingCt1 v.receivingEk x23 pa sa
                    (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
                have hmb1 := merge_uninit_2 (ab 0 + 0x12e0#64) 0x80 0x38 (by omega)
                have hmb2 := merge_uninit_2 (ab 0 + 0x12e0#64) 0xb8 0x28 (by omega)
                exact VDec.IR.IRReaches.conseq (by sep_rw [hmb1]; sep_rw [hmb2]; sep_perm) hk
          | some u =>
            dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
            ir_pure_left hbu
            ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e0#64) u.hdr]
            ir_exists cap0; ir_exists ptr0; ir_pure_left hc0
            ir_enter; ir_steps; ir_branch_bv hbr1
            · exfalso; have : BitVec.ofNat 64 cap0 + 3#64 ≥ 2#64 := by have := hc0.2.2.1; bv_omega
              exact absurd (by simpa using hbr1) (by bv_omega)
            · ir_enter
              have hcc := cc_xor_msb_false cap0 hc0.2.2.1
              have hnotlt : ¬ (cap0 % 18446744073709551616 ^^^ 9223372036854775808 < 11) := by
                intro h
                exact xor_msb_ge_of_lt cap0 hc0.2.2.1 (BitVec.lt_def.mpr (by simpa [BitVec.toNat_xor] using h))
              have hcsel : (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 cap0 ^^^ 0x8000000000000000#64) 0xb#64) = true
                  then BitVec.ofNat 64 cap0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = 7#64 := by
                rw [hcc]; simp
              ir_branch_bv hbr2
              · exfalso; simp [hnotlt] at hbr2
              · simp only [hcsel]
                ir_enter
                rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
                ir_step_slice; ir_steps; ir_switch 0xa4#64
                have hhdr : (ptsToU64 (ab 0 + 0x12e0#64) .full (BitVec.ofNat 64 cap0) ∗
                    ptsToU64 (ab 0 + 0x12e0#64 + 8#64) .full ptr0 ∗
                    ptsToU64 (ab 0 + 0x12e0#64 + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
                    (if cap0 = 0 then emp else ptsTo ptr0 .full u.hdr ∗
                      (ptsToUninit (ptr0 + BitVec.ofNat 64 u.hdr.length) (cap0 - u.hdr.length) ∗ m.Block ptr0 cap0))) ⊢
                    SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64) .full u.hdr := by
                  rw [spqrByteVecOwn_unfold]
                  refine Entails.trans ?_ (sepExists_intro _ cap0)
                  refine Entails.trans ?_ (sepExists_intro _ ptr0)
                  exact pure_sepConj_intro_left hc0 Entails.rfl
                have hrepack : (ptsToU64 (ab 0 + 0x12e0#64) .full (BitVec.ofNat 64 cap0) ∗
                    ptsToU64 (ab 0 + 0x12e0#64 + 8#64) .full ptr0 ∗
                    ptsToU64 (ab 0 + 0x12e0#64 + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
                    (if cap0 = 0 then emp else ptsTo ptr0 .full u.hdr ∗
                      (ptsToUninit (ptr0 + BitVec.ofNat 64 u.hdr.length) (cap0 - u.hdr.length) ∗ m.Block ptr0 cap0)) ∗
                    SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64 + 0x18#64) .full u.es ∗
                    SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64 + 0x30#64) .full u.ct1 ∗
                    OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e0#64 + 0x48#64) .full u.auth ∗
                    ptsToU64 (ab 0 + 0x12e0#64 + 0x78#64) .full u.epoch) ⊢
                    OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full (some u) := by
                  unfold OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
                  refine pure_sepConj_intro_left hbu ?_
                  sep_rw [hhdr]; sep_perm
                refine VDec.IR.IRReaches.conseq (by sep_rw [hrepack]; simp only [BitVec.add_assoc]; sep_perm)
                  (drop_b251_ct1_sampled pl m F K B abortPre callocStack ab retQ (some u) v.sendingCt1 v.receivingEk x23 pa sa
                    (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
                have hmb1 := merge_uninit_2 (ab 0 + 0x12e0#64) 0x80 0x38 (by omega)
                have hmb2 := merge_uninit_2 (ab 0 + 0x12e0#64) 0xb8 0x28 (by omega)
                exact VDec.IR.IRReaches.conseq (by sep_rw [hmb1]; sep_rw [hmb2]; sep_perm) hk
        | ekReceivedCt1Sampled v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000008#64, 8#64, 0x125#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000008#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0xc0#64) tail 32 htl]
              dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b298_ek_recvd_ct1_sampled pl m F K B abortPre callocStack ab retQ v.uc v.sendingCt1 x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0xc0#64) 32 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x80 0x38 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0xb8 32 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | ct1Acknowledged v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · exfalso; simp at hbr2
            · step_b198_switch 0x8000000000000009#64, 9#64, 0x66#64
              ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x8000000000000009#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0xb0#64) tail 48 htl]
              dsimp only [ChunkedCt1AcknowledgedPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b231_ct1_ack pl m F K B abortPre callocStack ab retQ v.uc v.receivingEk x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0xb0#64) 48 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x80 0x28 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0xa8 48 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
        | ct2Sampled v =>
          dsimp only []
          ir_exists tail; ir_pure_left ⟨_, htl⟩
          ir_enter; ir_steps; ir_branch_bv hbr1
          · exfalso; simp at hbr1
          · ir_enter; ir_branch_bv hbr2
            · ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x800000000000000a#64]
              ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x78#64) tail 104 htl]
              dsimp only [ChunkedCt2SampledPBOwn]; ir_pure_left _
              refine VDec.IR.IRReaches.conseq (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b291_ct2_sampled pl m F K B abortPre callocStack ab retQ v.sendingCt2 v.uc x23 pa sa
                  (ptsToUninit (ab 0 + 0x12e0#64) 8 ∗ ptsToUninit (ab 0 + 0x12e0#64 + 0x78#64) 104 ∗
                   ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hmb := merge_uninit_2 (ab 0 + 0x12e8#64) 0x38 0x38 (by omega)
              have hm := merge_uninit_tag_tail (ab 0 + 0x12e0#64) 0x70 104 (by omega) (by omega)
              exact VDec.IR.IRReaches.conseq (by sep_rw [hmb]; sep_rw [hm]; sep_perm) hk
            · exfalso; simp at hbr2

/-- `B192..B195`: drops `PqRatchetStatePBOwn` (`0x160` B at `ab 0 + 0x1260`), joining `B99`. -/
theorem b192_drop_pq_state_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqJt : Dfrac) (st : PqRatchetState) (chainCap x23 : BitVec 64)
    (hchain : (chainCap + 1#64 == 0#64) = st.chain.isNone)
    (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗ ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 192 [.i64 chainCap, .i64 x23]
      (PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full st ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  have h194 : ∀ (P0 : SepProp),
      (P0 ⊢ (ptsToUninit (ab 0 + 0x1260#64) 0x30 ∗
             OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
             OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
             ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 194 [.i64 chainCap, .i64 x23] P0 := by
    intro P0 hP0
    refine VDec.IR.IRReaches.conseq hP0 ?_
    have hk196 := b196_drop_v1_state_ok pl m F K B abortPre callocStack ab retQ dqJt st.inner x23 pa sa
      (ptsToUninit (ab 0 + 0x1260#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1290#64) 0x50 ∗ R) ?_
    · cases hch : st.chain with
      | none =>
        rw [hch] at hchain; simp only [Option.isNone_none] at hchain
        dsimp only [OptChainPBOwn]
        ir_exists tailC; ir_pure_left ⟨_, htC⟩
        ir_enter; ir_branch_bv hbr
        · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x1290#64) vecNoneNicheWord tailC 72 htC (by omega)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk196
        · exfalso; simp [hchain] at hbr
      | some ch =>
        rw [hch] at hchain; simp only [Option.isNone_some] at hchain
        dsimp only [OptChainPBOwn]
        ir_enter; ir_branch_bv hbr
        · exfalso; simp [hchain] at hbr
        · ir_enter
          ir_call (dropGlueFixedSpec m.Heap (ab 0 + 0x1290#64) 0x50 (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch) pa sa (64 + m.freeStackNeed))
          · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk196
          · exact ⟨ab 0 + 0x1290#64, ch, pa, sa, rfl⟩
    · have hm1 := merge_uninit_2 (ab 0 + 0x1260#64) 0x30 0x50 (by omega)
      have hm2 := merge_uninit_2 (ab 0 + 0x1260#64) 0x80 0xe0 (by omega)
      exact VDec.IR.IRReaches.conseq (by sep_rw [hm1]; sep_rw [hm2]; sep_perm) hk
  dsimp only [PqRatchetStatePBOwn]
  ir_pure_left _
  cases hvn : st.versionNegotiation with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    ir_exists tailV; ir_pure_left ⟨_, htV⟩
    ir_enter; ir_steps; ir_branch_bv hbr
    · ir_sep_rw [optNiche_to_uninit (ab 0 + 0x1260#64) vecNoneNicheWord tailV 40 htV (by omega)]
      exact h194 _ (by simp only [BitVec.add_assoc]; sep_perm)
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    ir_exists padV; ir_pure_left ⟨_, hpV⟩
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
    ir_exists capV; ir_exists ptrV; ir_pure_left hcV
    ir_enter; ir_steps; ir_branch_bv hbr
    · have hcz : capV = 0 := slt_one_of_lt63 hcV.2.2.1 (by simpa using hbr)
      subst hcz; simp only [ite_true]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x1260#64) 0#64 ptrV (BitVec.ofNat 64 vn.authKey.length)]
      ir_sep_rw [optChainParams_to_uninit (ab 0 + 0x1260#64 + 0x18#64) vn.chainParams]
      ir_sep_rw [ptsToU32_to_uninit (ab 0 + 0x1260#64 + 0x24#64) vn.direction]
      ir_sep_rw [ptsToU32_to_uninit (ab 0 + 0x1260#64 + 0x28#64) vn.minVersion]
      ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1260#64 + 0x2c#64) padV 4 hpV]
      have hm1 := merge_uninit_2 (ab 0 + 0x1260#64) 24 12 (by omega)
      have hm2 := merge_uninit_2 (ab 0 + 0x1260#64) 36 4 (by omega)
      have hm3 := merge_uninit_2 (ab 0 + 0x1260#64) 40 4 (by omega)
      have hm4 := merge_uninit_2 (ab 0 + 0x1260#64) 44 4 (by omega)
      exact h194 _ (by sep_rw [hm1]; sep_rw [hm2]; sep_rw [hm3]; sep_rw [hm4]; simp only [BitVec.add_assoc]; sep_perm)
    · have hcnz : capV ≠ 0 := by
        intro h; subst h; simp at hbr
      simp only [hcnz, ite_false]
      ir_enter; ir_steps
      ir_sep_rw [byteVec_buf_to_uninit ptrV vn.authKey capV hcV.2.1 (by omega)]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block ptrV capV pa sa m.freeStackNeed)
      · ir_steps
        ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x1260#64) (BitVec.ofNat 64 capV) ptrV (BitVec.ofNat 64 vn.authKey.length)]
        ir_sep_rw [optChainParams_to_uninit (ab 0 + 0x1260#64 + 0x18#64) vn.chainParams]
        ir_sep_rw [ptsToU32_to_uninit (ab 0 + 0x1260#64 + 0x24#64) vn.direction]
        ir_sep_rw [ptsToU32_to_uninit (ab 0 + 0x1260#64 + 0x28#64) vn.minVersion]
        ir_sep_rw [ptsTo_full_to_uninit_len (ab 0 + 0x1260#64 + 0x2c#64) padV 4 hpV]
        have hm1 := merge_uninit_2 (ab 0 + 0x1260#64) 24 12 (by omega)
        have hm2 := merge_uninit_2 (ab 0 + 0x1260#64) 36 4 (by omega)
        have hm3 := merge_uninit_2 (ab 0 + 0x1260#64) 40 4 (by omega)
        have hm4 := merge_uninit_2 (ab 0 + 0x1260#64) 44 4 (by omega)
        exact h194 _ (by sep_rw [hm1]; sep_rw [hm2]; sep_rw [hm3]; sep_rw [hm4]; simp only [BitVec.add_assoc]; sep_perm)
      · exact ⟨ptrV, capV, pa, sa, rfl⟩
      · exact ⟨rfl, hcV.2.2.2.1⟩

private theorem b190_bit0_zero_iff (dropCap : Nat) (dropFlag : BitVec 64)
    (hcap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) :
    (BitVec.zeroExtend 64
        (if decide (2 ^ 64 ≤ (BitVec.ofNat 64 dropCap - 1#64).toNat + (2#64 : BitVec 64).toNat) = true
         then 0#32 else BitVec.truncate 32 dropFlag)).getLsbD 0 = false ↔
      ¬ (dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64) := by
  have hc : decide (2 ^ 64 ≤ (BitVec.ofNat 64 dropCap - 1#64).toNat + (2#64 : BitVec 64).toNat) =
      decide (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) := by
    rcases hcap with rfl | hneg | hlt
    · decide
    · rw [hneg]; simp
    · by_cases hz : dropCap = 0
      · subst hz; decide
      · have hne : BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 := by bv_omega
        simp only [hz, hne, or_self, decide_false]
        have hlt2 : (BitVec.ofNat 64 dropCap - 1#64).toNat + (2#64 : BitVec 64).toNat < 2 ^ 64 := by bv_omega
        exact decide_eq_false (by omega)
  rw [hc]
  by_cases hskip : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64
  · simp only [hskip, decide_true, ↓reduceIte]
    constructor
    · intro _; rcases hskip with rfl | hneg <;> intro ⟨_, h1, h2⟩ <;> contradiction
    · intro _; decide
  · simp only [hskip, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnot : dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 := not_or.mp hskip
    simp only [hnot.1, hnot.2, ne_eq, not_false_eq_true, and_true]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
      show 0 < 64 by omega, show 0 < 32 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp

private theorem sret_uninit_split (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 0x48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
       ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗
       ptsToUninit (sretPtr + 0x38#64) 16) := by
  have h1 := (@ptsToUninit_add sretPtr 16 56 (by omega))
  have h2 := (@ptsToUninit_add (sretPtr + 0x10#64) 16 40 (by omega))
  have h3 := (@ptsToUninit_add (sretPtr + 0x20#64) 16 24 (by omega))
  have h4 := (@ptsToUninit_add (sretPtr + 0x30#64) 8 16 (by omega))
  have ha1 : (sretPtr + 0x10#64) + BitVec.ofNat 64 16 = sretPtr + 0x20#64 := by bv_omega
  have ha2 : (sretPtr + 0x20#64) + BitVec.ofNat 64 16 = sretPtr + 0x30#64 := by bv_omega
  have ha3 : (sretPtr + 0x30#64) + BitVec.ofNat 64 8 = sretPtr + 0x38#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4
  rw [show (0x48 : Nat) = 16 + 56 by rfl, h1]
  rw [show (56 : Nat) = 16 + 40 by rfl, show BitVec.ofNat 64 16 = 0x10#64 by rfl, h2]
  rw [show (40 : Nat) = 16 + 24 by rfl, h3]
  rw [show (24 : Nat) = 8 + 16 by rfl, h4]

/-- `B186..B191`: packs `Result<Send, Error>::Ok` into `sretPtr`, drops key/optional buffer and
`PqRatchetStatePBOwn` (`B192`), joining `B99`. -/
theorem b186_store_send_and_drop_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqJt : Dfrac) (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (stateBs msgBs keyBs : List (BitVec 8))
    (keyCap : Nat) (keyPtr : BitVec 64)
    (hkey : keyBs.length ≤ keyCap ∧ keyCap < 2 ^ 63 ∧ keyPtr ≠ 0#64 ∧ keyPtr.toNat + keyCap ≤ 2 ^ 64)
    (dropCap : Nat) (dropPtr dropFlag : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (st : PqRatchetState) (chainCap x23 : BitVec 64)
    (hchain : (chainCap + 1#64 == 0#64) = st.chain.isNone)
    (pa sa : Nat) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 99 [.i64 x23]
      (SendResultOwn m.Block sretPtr .full
          (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
       ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
       ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗
       ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 (BitVec.ofNat 64 dropCap), .i64 dropPtr, .i64 chainCap, .i64 x23]
      (ptsToUninit sretPtr 0x48 ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x590#64) .full stateBs ∗
       SpqrByteVecOwn m.Block (ab 0 + 0xff0#64) .full msgBs ∗
       ptsToU64 (ab 0 + 0x08#64) .full keyPtr ∗
       ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 keyBs.length) ∗
       ptsToU64 (ab 0 + 0x20#64) .full dropFlag ∗
       ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 keyCap) ∗
       (if keyCap = 0 then emp
        else ptsTo keyPtr .full keyBs ∗
          ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗
          m.Block keyPtr keyCap) ∗
       (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
        then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
       PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full st ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) := by
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x590#64) stateBs]
  ir_exists capS; ir_exists ptrS; ir_pure_left hcS
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0xff0#64) msgBs]
  ir_exists capM; ir_exists ptrM; ir_pure_left hcM
  have h190 : ∀ (P0 : SepProp),
      (P0 ⊢ (SendResultOwn m.Block sretPtr .full
               (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
             ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
             ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
             ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
             (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
              then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
             PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full st ∗
             ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 190
        [.i64 (BitVec.ofNat 64 dropCap), .i64 dropFlag, .i64 dropPtr, .i64 chainCap, .i64 x23] P0 := by
    intro P0 hP0
    refine VDec.IR.IRReaches.conseq hP0 ?_
    have hk192 := b192_drop_pq_state_ok pl m F K B abortPre callocStack ab retQ dqJt st chainCap x23 hchain pa sa
      (SendResultOwn m.Block sretPtr .full
          (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
       ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
       ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗ R)
      (VDec.IR.IRReaches.conseq (by sep_perm) hk)
    ir_enter; ir_branch_bv hbr
    · have hskip := (b190_bit0_zero_iff dropCap dropFlag hdropCap).mp (by simpa using hbr)
      simp only [hskip, ite_false]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk192
    · have hdo : dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 :=
        Classical.byContradiction fun hc => by
          have h0 := (b190_bit0_zero_iff dropCap dropFlag hdropCap).mpr hc
          rw [h0] at hbr; simp at hbr
      simp only [hdo.1, hdo.2.1, hdo.2.2, ne_eq, not_false_eq_true, and_self, ite_true]
      have hptr := hdrop hdo.1 hdo.2.1 hdo.2.2
      ir_enter
      ir_call (freeBlockNoRefundSpec m.Heap m.Block dropPtr dropCap pa sa m.freeStackNeed)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk192
      · exact ⟨dropPtr, dropCap, pa, sa, rfl⟩
  ir_sep_rw [sret_uninit_split sretPtr]
  ir_enter; ir_steps
  -- `B186` writes `storeQ` at `0x1078` (`4192 + 24`) then loads `loadQ` at `0x1070` and `0x1080`
  ir_sep_rw [ptsTo_leBytes128_eq_u64_pair (ab 0 + BitVec.ofInt 64 4192 + 24#64) (BitVec.ofNat 64 capM) ptrM]
  ir_steps
  ir_branch_bv hkey0
  · -- keyBs.length == 0 -> B188 (store -1 at sretPtr + 0x30, free keyCap if ≠ 0)
    have hke : keyBs.isEmpty = true := by
      have : (BitVec.ofNat 64 keyBs.length).toNat = 0 := by rw [of_decide_eq_true hkey0]; rfl
      rw [BitVec.toNat_ofNat] at this
      have : keyBs.length = 0 := by omega
      cases keyBs with | nil => rfl | cons _ _ => simp at this
    rw [hke] at h190; simp only [ite_true] at h190
    ir_alloca_reclaim (ab 0 + 0x1060#64), 0x30
    ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x10
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair sretPtr (BitVec.ofNat 64 capS) ptrS]
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair (sretPtr + 0x10#64) (BitVec.ofNat 64 stateBs.length) (BitVec.ofNat 64 capM)]
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair (sretPtr + 0x20#64) ptrM (BitVec.ofNat 64 msgBs.length)]
    ir_materialize_uninit (sretPtr + 0x38#64), kTail, hkTail
    have hS : (ptsToU64 sretPtr .full (BitVec.ofNat 64 capS) ∗ ptsToU64 (sretPtr + 8#64) .full ptrS ∗
        ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 stateBs.length) ∗
        (if capS = 0 then emp else ptsTo ptrS .full stateBs ∗
          (ptsToUninit (ptrS + BitVec.ofNat 64 stateBs.length) (capS - stateBs.length) ∗ m.Block ptrS capS))) ⊢
        SpqrByteVecOwn m.Block sretPtr .full stateBs := by
      rw [spqrByteVecOwn_unfold]
      refine Entails.trans ?_ (sepExists_intro _ capS)
      refine Entails.trans ?_ (sepExists_intro _ ptrS)
      exact pure_sepConj_intro_left ⟨by omega, hcS.2⟩ (by sep_perm)
    have hM : (ptsToU64 (sretPtr + 0x10#64 + 8#64) .full (BitVec.ofNat 64 capM) ∗
        ptsToU64 (sretPtr + 0x20#64) .full ptrM ∗
        ptsToU64 (sretPtr + 0x20#64 + 8#64) .full (BitVec.ofNat 64 msgBs.length) ∗
        (if capM = 0 then emp else ptsTo ptrM .full msgBs ∗
          (ptsToUninit (ptrM + BitVec.ofNat 64 msgBs.length) (capM - msgBs.length) ∗ m.Block ptrM capM))) ⊢
        SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs := by
      rw [spqrByteVecOwn_unfold]
      refine Entails.trans ?_ (sepExists_intro _ capM)
      refine Entails.trans ?_ (sepExists_intro _ ptrM)
      refine pure_sepConj_intro_left ⟨by bv_omega, hcM.2⟩ ?_
      simp only [BitVec.add_assoc]; sep_perm
    have hK : (ptsToU64 (sretPtr + 0x30#64) .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 0x38#64) .full kTail) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full none := by
      unfold SpqrOptByteVecOwn Protocol.DefsLayout.OptVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ kTail)
      refine pure_sepConj_intro_left ⟨by bv_omega, hkTail⟩ ?_
      simp only [vecNoneNicheWord, BitVec.add_assoc]; sep_perm
    have hsend : (SpqrByteVecOwn m.Block sretPtr .full stateBs ∗
        SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs ∗
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full none) ⊢
        SendResultOwn m.Block sretPtr .full (.ok { state := stateBs, msg := msgBs, key := none }) := by
      unfold SendResultOwn
      exact pure_sepConj_intro_left hsret Entails.rfl
    ir_sep_rw [hS, hM]
    ir_enter; ir_steps
    ir_branch_bv hkcz
    · have hk0 : keyCap = 0 := by
        have : (BitVec.ofNat 64 keyCap).toNat = 0 := by rw [of_decide_eq_true hkcz]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      subst hk0; simp only [ite_true]
      ir_sep_rw [hK, hsend]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)]
      ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag 0#64]
      exact h190 _ (by sep_perm)
    · have hknz : keyCap ≠ 0 := by intro h; subst h; simp at hkcz
      simp only [hknz, ite_false]
      ir_sep_rw [hK, hsend]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)]
      ir_sep_rw [vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)]
      ir_enter; ir_steps
      ir_sep_rw [byteVec_buf_to_uninit keyPtr keyBs keyCap hkey.1 (by omega)]
      ir_call (freeBlockNoRefundSpec m.Heap m.Block keyPtr keyCap pa sa m.freeStackNeed)
      · ir_steps
        ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr]
        ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag (BitVec.ofNat 64 keyCap)]
        exact h190 _ (by sep_perm)
      · exact ⟨keyPtr, keyCap, pa, sa, rfl⟩
      · exact ⟨rfl, hkey.2.2.1⟩
  · -- keyBs.length ≠ 0 -> B187 (store Some(key) at sretPtr + 0x30..0x48)
    have hke : keyBs.isEmpty = false := by
      cases h : keyBs with
      | nil => rw [h] at hkey0; simp at hkey0
      | cons _ _ => rfl
    rw [hke] at h190; simp only [Bool.false_eq_true, ite_false] at h190
    ir_alloca_reclaim (ab 0 + 0x1060#64), 0x30
    ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x10
    ir_enter; ir_steps
    ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)]
    ir_sep_rw [vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)]
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair sretPtr (BitVec.ofNat 64 capS) ptrS]
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair (sretPtr + 0x10#64) (BitVec.ofNat 64 stateBs.length) (BitVec.ofNat 64 capM)]
    ir_sep_rw [ptsTo_leBytes128_eq_u64_pair (sretPtr + 0x20#64) ptrM (BitVec.ofNat 64 msgBs.length)]
    ir_sep_rw [ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr]
    ir_sep_rw [vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag (BitVec.ofNat 64 keyCap)]
    have hS : (ptsToU64 sretPtr .full (BitVec.ofNat 64 capS) ∗ ptsToU64 (sretPtr + 8#64) .full ptrS ∗
        ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 stateBs.length) ∗
        (if capS = 0 then emp else ptsTo ptrS .full stateBs ∗
          (ptsToUninit (ptrS + BitVec.ofNat 64 stateBs.length) (capS - stateBs.length) ∗ m.Block ptrS capS))) ⊢
        SpqrByteVecOwn m.Block sretPtr .full stateBs := by
      rw [spqrByteVecOwn_unfold]
      refine Entails.trans ?_ (sepExists_intro _ capS)
      refine Entails.trans ?_ (sepExists_intro _ ptrS)
      exact pure_sepConj_intro_left ⟨by omega, hcS.2⟩ (by sep_perm)
    have hM : (ptsToU64 (sretPtr + 0x10#64 + 8#64) .full (BitVec.ofNat 64 capM) ∗
        ptsToU64 (sretPtr + 0x20#64) .full ptrM ∗
        ptsToU64 (sretPtr + 0x20#64 + 8#64) .full (BitVec.ofNat 64 msgBs.length) ∗
        (if capM = 0 then emp else ptsTo ptrM .full msgBs ∗
          (ptsToUninit (ptrM + BitVec.ofNat 64 msgBs.length) (capM - msgBs.length) ∗ m.Block ptrM capM))) ⊢
        SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs := by
      rw [spqrByteVecOwn_unfold]
      refine Entails.trans ?_ (sepExists_intro _ capM)
      refine Entails.trans ?_ (sepExists_intro _ ptrM)
      refine pure_sepConj_intro_left ⟨by bv_omega, hcM.2⟩ ?_
      simp only [BitVec.add_assoc]; sep_perm
    have hK : (ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 keyCap) ∗
        ptsToU64 (sretPtr + 0x30#64 + 8#64) .full keyPtr ∗
        ptsToU64 (sretPtr + 0x40#64) .full (BitVec.ofNat 64 keyBs.length) ∗
        (if keyCap = 0 then emp else ptsTo keyPtr .full keyBs ∗
          ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap)) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full (some keyBs) := by
      dsimp only [SpqrOptByteVecOwn, Protocol.DefsLayout.OptVecU8Own]
      rw [show Protocol.DefsLayout.RustVecU8Own = SpqrByteVecOwn from rfl, spqrByteVecOwn_unfold]
      refine Entails.trans ?_ (sepExists_intro _ keyCap)
      refine Entails.trans ?_ (sepExists_intro _ keyPtr)
      refine pure_sepConj_intro_left ⟨by bv_omega, hkey⟩ ?_
      simp only [BitVec.add_assoc]; sep_perm
    have hsend : (SpqrByteVecOwn m.Block sretPtr .full stateBs ∗
        SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs ∗
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full (some keyBs)) ⊢
        SendResultOwn m.Block sretPtr .full (.ok { state := stateBs, msg := msgBs, key := some keyBs }) := by
      unfold SendResultOwn
      exact pure_sepConj_intro_left hsret Entails.rfl
    ir_sep_rw [hS, hM, hK, hsend]
    exact h190 _ (by sep_perm)

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop
