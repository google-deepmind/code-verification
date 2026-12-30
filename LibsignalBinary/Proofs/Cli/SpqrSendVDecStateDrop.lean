/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Common.FastSep

/-!
# VDec Proof of Inlined `PqRatchetState` Drop & Send Result Packing (`Cli.SpqrSendVDecStateDrop`)

Proves `B187..B311` + `B98..B99` of `GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp.cliSpqrSendCoins_l2`:
packs `Result<Send, Error>::Ok` into `sretPtr`, drops the old `Option<VersionNegotiation>`,
and runs the full inlined `drop_in_place<PqRatchetState>` (all 12 `V1State` variants including
the 6 `PolynomialDecoder` `Vec<Vec<u8>>` drop loops) down to `B100`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro bupd_mono bupd_trans bupd_sepConj bupd_frame_r bupd_frame_l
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
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  SpqrSendAbOk hab_off cliSpqrSendEnvCtx
  listAt regsOfGpr call_void call_void_bupd frame_pure_pre
  ptsTo_full_to_uninit_len ptsToU64_to_uninit ptsToU32_to_uninit
  byteVec_buf_to_uninit uninit_pair optNiche_to_uninit vecHdr_to_uninit
  polyDecFields_to_uninit optChainParams_to_uninit cap_mul24_bv
  spqrByteVecOwn_unfold pack_spqrByteVecOwn xor_msb_ge_of_lt
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Local Pure, Bupd, & Jump-Table Helpers -/

private theorem byteVecSlice_cons_eq (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (x : List (BitVec 8)) (xs : List (List (BitVec 8))) :
    SpqrByteVecSliceOwn block base .full (x :: xs) =
      (SpqrByteVecOwn block base .full x ∗ SpqrByteVecSliceOwn block (base + 24#64) .full xs) := rfl

private theorem wp_if_split {P A B : SepProp} {c : Bool}
    (ht : c = true → P ⊢ A) (hf : c = false → P ⊢ B) :
    P ⊢ if c = true then A else B := by
  cases c
  · simp only [Bool.false_eq_true, ite_false]; exact hf rfl
  · simp only [ite_true]; exact ht rfl

private theorem apply_lhs {P A B Frame Q : SepProp}
    (hSplit : P ⊢ A ∗ Frame) (hStep : A ⊢ B) (hCont : (B ∗ Frame) ⊢ Q) : P ⊢ Q :=
  Entails.trans hSplit (Entails.trans (sepConj_mono hStep Entails.rfl) hCont)

private theorem bupd_merge2 {A B : SepProp} {a1 a2 : BitVec 64} {n1 n2 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = tot) :
    (A ∗ B) ⊢ |==> ptsToUninit a1 tot := by
  subst hsum
  exact Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (AtomSep.ptsToUninit_coalesce_entails haddr)))

private theorem bupd_uninit_pair {a1 a2 : BitVec 64} {n1 n2 tot : Nat}
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = tot) :
    ((|==> ptsToUninit a1 n1) ∗ (|==> ptsToUninit a2 n2)) ⊢ |==> ptsToUninit a1 tot :=
  bupd_merge2 Entails.rfl Entails.rfl ha2 hsum

private theorem bupd_merge3 {A B C : SepProp} {a1 a2 a3 : BitVec 64} {n1 n2 n3 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (hsum : n1 + n2 + n3 = tot) :
    (A ∗ B ∗ C) ⊢ |==> ptsToUninit a1 tot :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C) ⊢ (A ∗ B) ∗ C)
    (bupd_merge2 (bupd_merge2 h1 h2 ha2 rfl) h3 ha3 hsum)

private theorem bupd_merge4 {A B C D : SepProp} {a1 a2 a3 a4 : BitVec 64} {n1 n2 n3 n4 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3) (h4 : D ⊢ |==> ptsToUninit a4 n4)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (ha4 : a1 + BitVec.ofNat 64 (n1 + n2 + n3) = a4) (hsum : n1 + n2 + n3 + n4 = tot) :
    (A ∗ B ∗ C ∗ D) ⊢ |==> ptsToUninit a1 tot :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ D) ⊢ (A ∗ B ∗ C) ∗ D)
    (bupd_merge2 (bupd_merge3 h1 h2 h3 ha2 ha3 rfl) h4 ha4 hsum)

private theorem bupd_merge_tag_tail {p p1 p2 : BitVec 64} {bodySz tailSz : Nat}
    (hp1 : p + 8#64 = p1) (hp2 : p + BitVec.ofNat 64 (8 + bodySz) = p2)
    (hsum : 8 + bodySz + tailSz = 0xe0) :
    ((|==> ptsToUninit p 8) ∗ (|==> ptsToUninit p1 bodySz) ∗ (|==> ptsToUninit p2 tailSz)) ⊢
      |==> ptsToUninit p 0xe0 :=
  bupd_merge3 Entails.rfl Entails.rfl Entails.rfl hp1 hp2 hsum

private theorem elim_pure_left_assoc {P : Prop} {A Frame Q : SepProp}
    (h : P → (A ∗ Frame) ⊢ Q) : ((⌜P⌝ ∗ A) ∗ Frame) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); (try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

private theorem elim_uninit_frame {a : BitVec 64} {n : Nat} {Pre Frame Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (hSplit : Pre ⊢ ptsToUninit a n ∗ Frame)
    (hCont : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo a .full bs ∗ Frame) ⊢ Q) :
    Pre ⊢ Q :=
  Entails.trans hSplit (AtomSep.IPM.ElimUninit.elim_uninit a n Frame hCont)

private theorem ptsTo_v128_eq_u64_pair (p : BitVec 64) (v0 v1 : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 (v1 ++ v0))) =
      (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1) := by
  have h : Val.encodeLE .w128 (.v128 (v1 ++ v0)) = Arm64.leBytes128 (v1 ++ v0) := rfl
  rw [h]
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

private theorem cap_eq_zero_of_bv_eq {cap : Nat} (h63 : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap == 0#64) = true) : cap = 0 := by
  have : (BitVec.ofNat 64 cap).toNat = 0 := by rw [of_decide_eq_true h]; rfl
  rw [BitVec.toNat_ofNat] at this; omega

private theorem dropCap_skip_iff (dropCap : Nat) (dropFlag : BitVec 64)
    (hcap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63) :
    (BitVec.zeroExtend 64
        (if ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 dropCap - 1#64) 2#64 = true
         then 0#32 else BitVec.truncate 32 dropFlag) &&& 1#64 == 0#64) = true ↔
      ¬ (dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64) := by
  have hovf : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 dropCap - 1#64) 2#64 =
      decide (dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64) := by
    unfold ProofLib.V4.evalOvfPred ProofLib.V4.W.bits
    rcases hcap with rfl | hneg | hlt
    · decide
    · rw [hneg]; simp
    · by_cases hz : dropCap = 0
      · subst hz; decide
      · have hne : BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 := by bv_omega
        simp only [hz, hne, or_self, decide_false]
        have hlt2 : (BitVec.ofNat 64 dropCap - 1#64).toNat + (2#64 : BitVec 64).toNat < 2 ^ 64 := by bv_omega
        exact decide_eq_false (by omega)
  rw [hovf]
  by_cases hskip : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64
  · simp only [hskip, decide_true, ↓reduceIte]
    exact ⟨fun _ => by rcases hskip with rfl | hneg <;> intro ⟨_, _, _⟩ <;> contradiction, fun _ => by decide⟩
  · simp only [hskip, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnot := not_or.mp hskip
    simp only [hnot.1, hnot.2, ne_eq, not_false_eq_true, and_true, beq_iff_eq]
    constructor
    · intro h heq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
        show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      rw [Nat.and_one_is_mod] at ht
      omega
    · intro hne
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
        show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl]
      rw [Nat.and_one_is_mod]
      omega

section StateDrop

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) (cfg : Arm64CallCfg)
  (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)

local macro "spqrWP" bid:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) cfg cliSpqrSendCoins_l2 ab retQ tailQ
      (fun out _ => onExit out) $bid $args)

/-- `B99 -> B100`: deallocates `ptr` of size `req`, absorbing `|==>` on `P_buf`. -/
theorem b99_dealloc_to_b100 (ptr : BitVec 64) (req : Nat) (x23 align : BitVec 64)
    (pa sa : Nat) (P_buf R : SepProp) (hptr : ptr ≠ 0#64)
    (hP_buf : P_buf ⊢ |==> ptsToUninit ptr req)
    (hk : (m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (P_buf ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 99, [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 req), .int .w64 x23, .int .w64 align] := by
  prog_steps 3
  apply call_void_bupd (xs := [ptr, BitVec.ofNat 64 req, align])
    (Pre1 := P_buf ∗ m.Block ptr req ∗ m.Heap pa sa)
    (abi := freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
  · sep_frame; exact Entails.rfl
  · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
    refine Entails.trans (sepConj_mono hP_buf Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact pure_sepConj_intro_left ⟨rfl, hptr⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ptr, req, pa, sa, rfl⟩
  · rfl
  · dsimp only [freeBlockNoRefundSpec]; prog_steps 1; exact Entails.trans (by sep_perm) hk

/-- `B98 -> B99 -> B100`: sets alignment arg `1` and jumps to `B99`. -/
theorem b98_dealloc_to_b100 (ptr : BitVec 64) (req : Nat) (x23 : BitVec 64)
    (pa sa : Nat) (P_buf R : SepProp) (hptr : ptr ≠ 0#64)
    (hP_buf : P_buf ⊢ |==> ptsToUninit ptr req)
    (hk : (m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (P_buf ∗ m.Block ptr req ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 98, [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 req), .int .w64 x23] := by
  prog_steps 3
  exact b99_dealloc_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
    ptr req x23 1#64 pa sa P_buf R hptr hP_buf hk

private theorem b290_dealloc_nested_to_b100 (cap : Nat) (bufPtr x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp) (hcap : cap * 24 < 2 ^ 63) (hptr : bufPtr ≠ 0#64)
    (hk : (m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    ((if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) ∗
     m.Heap pa sa ∗ R) ⊢
      spqrWP 290, [.int .w64 bufPtr, .int .w64 x23, .int .w64 (BitVec.ofNat 64 cap)] := by
  prog_steps 5
  refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
  · have hcz : cap = 0 := cap_eq_zero_of_bv_eq (by omega) hbr
    subst hcz; simp only [ite_true]; exact Entails.trans (by sep_perm) hk
  · have hcnz : cap ≠ 0 := by intro h; subst h; simp at hbr
    simp only [hcnz, ite_false]
    prog_steps 6
    rw [cap_mul24_bv cap hcap]
    apply call_void_bupd (xs := [bufPtr, BitVec.ofNat 64 (cap * 24), 8#64])
      (Pre1 := (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24) ∗ m.Heap pa sa)
      (abi := freeBlockNoRefundSpec m.Heap m.Block bufPtr (cap * 24) pa sa m.freeStackNeed)
    · sep_frame; exact Entails.rfl
    · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨rfl, hptr⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨bufPtr, cap * 24, pa, sa, rfl⟩
    · rfl
    · dsimp only [freeBlockNoRefundSpec]; prog_steps 1; exact Entails.trans (by sep_perm) hk

/-! ## 2. Six `PolynomialDecoder` Drop Loops (`B226`, `B232`, `B246`, `B252`, `B270`, `B284`) -/

set_option hygiene false in
local macro "polydec_loop_step_tail" x:ident rest:ident ih:ident base:ident cur:ident
    Rf:ident hbnd:ident hrem:ident hdoneK:ident : tactic =>
  `(tactic| (
    prog_steps 10
    refine wp_if_split (fun hdone => ?_) (fun hdone => ?_)
    · have hrest0 : $rest = [] := by
        cases hrest : ($rest : List (List (BitVec 8))) with
        | nil => rfl
        | cons _ tl =>
          rw [hrest] at $hrem:ident $hbnd:ident hdone
          simp only [List.length_cons] at $hrem:ident $hbnd:ident hdone
          have : BitVec.ofNat 64 (tl.length + 1 + 1) ≠ 1#64 := by bv_omega
          exact absurd (by simpa [beq_iff_eq] using hdone) this
      subst hrest0; dsimp only [SpqrByteVecSliceOwn, Protocol.DefsLayout.RustVecU8SliceOwn]
      exact Entails.trans (by sep_perm) ($hdoneK trivial)
    · have hrest_pos : ($rest : List (List (BitVec 8))).length ≥ 1 := by
        cases hrest : ($rest : List (List (BitVec 8))) with
        | nil => rw [hrest] at hdone; simp at hdone
        | cons _ _ => simp
      have hrem' : (BitVec.ofNat 64 (($x :: $rest : List (List (BitVec 8))).length) - 1#64) =
          BitVec.ofNat 64 (($rest : List (List (BitVec 8))).length) := by simp only [List.length_cons]; bv_omega
      rw [hrem']
      refine Entails.trans (by sep_perm)
        ($ih ($base + 24#64) ($cur + 24#64) ((|==> ptsToUninit $base 24) ∗ $Rf) (by bv_omega)
          (by simp only [List.length_cons] at $hbnd:ident; bv_omega) hrest_pos fun _ => ?_)
      have hmerge : ((|==> ptsToUninit $base 24) ∗
          (|==> ptsToUninit ($base + 24#64) (($rest : List (List (BitVec 8))).length * 24))) ⊢
          |==> ptsToUninit $base (($x :: $rest : List (List (BitVec 8))).length * 24) :=
        bupd_uninit_pair rfl (by simp only [List.length_cons, Nat.add_mul]; omega)
      exact apply_lhs (by sep_perm) hmerge (Entails.trans (by sep_perm) ($hdoneK trivial))
  ))

set_option hygiene false in
/-- Prove the tail of dropping `OptPolyDecoderPBOwn m.Block slot .full opt` right before the niche check. -/
local macro "prove_drop_opt_polydec_tail" opt:term "," x23:ident pa:ident sa:ident R:term ","
    hk:ident slot:term "," bHead:term : tactic =>
  `(tactic| (
    refine Entails.trans (by sep_perm : _ ⊢ OptPolyDecoderPBOwn m.Block $slot .full $opt ∗ _) ?_
    cases $opt:term with
    | none =>
      dsimp only [OptPolyDecoderPBOwn]
      elim_ex tail; elim_pure ⟨_, htl⟩
      prog_steps 10
      refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
      · exact apply_lhs (by sep_perm) (optNiche_to_uninit $slot vecNoneNicheWord tail 32 htl (by omega))
          (Entails.trans (by sep_perm) $hk)
      · exfalso; simp [vecNoneNicheWord] at hbr
    | some pb =>
      dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
      elim_ex pad; elim_pure ⟨_, hpad⟩
      elim_ex cap; elim_ex bufPtr; elim_pure hnv
      prog_steps 10
      refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
      · exfalso
        have : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by have := hnv.2.2.1; bv_omega
        exact this (by simpa [beq_iff_eq] using hbr)
      · prog_steps 10
        refine wp_if_split (fun hlen0 => ?_) (fun hlen0 => ?_)
        · have hslot_recl :
              ((ptsToU64 $slot .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 ($slot + 8#64) .full bufPtr ∗
                ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder pb).pts.length)) ∗
               ptsToU32 ($slot + 0x18#64) .full (pbToProtoPolyDecoder pb).ptsNeeded ∗
               ptsToU32 ($slot + 0x1c#64) .full (pbToProtoPolyDecoder pb).polys ∗
               ptsToU8 ($slot + 0x20#64) .full (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) ∗
               ptsTo ($slot + 0x21#64) .full pad) ⊢ |==> ptsToUninit $slot 0x28 := by
            refine Entails.trans (sepConj_mono (vecHdr_to_uninit $slot (BitVec.ofNat 64 cap) bufPtr _) Entails.rfl) ?_
            refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))
            exact polyDecFields_to_uninit $slot (pbToProtoPolyDecoder pb).ptsNeeded
              (pbToProtoPolyDecoder pb).polys (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) pad hpad
          have hnil : (pbToProtoPolyDecoder pb).pts = [] := by
            have := cap_eq_zero_of_bv_eq (by have := hnv.2.1; have := hnv.2.2.1; omega) hlen0
            exact List.eq_nil_of_length_eq_zero this
          rw [hnil] at hslot_recl ⊢
          simp only [List.length_nil, ite_true] at hslot_recl ⊢
          have htail : (if cap = 0 then emp else SpqrByteVecSliceOwn m.Block bufPtr .full [] ∗
              (ptsToUninit (bufPtr + BitVec.ofNat 64 (0 * 24)) ((cap - 0) * 24) ∗ m.Block bufPtr (cap * 24))) ⊢
              (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) := by
            split
            · exact Entails.rfl
            · simp only [SpqrByteVecSliceOwn, Protocol.DefsLayout.RustVecU8SliceOwn, Nat.zero_mul,
                Nat.sub_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
              exact Entails.trans (by sep_perm) (sepConj_mono (bupd_intro _) Entails.rfl)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hslot_recl (sepConj_mono htail (Entails.rfl (P := m.Heap $pa $sa ∗ $R))))
              (Entails.trans (by sep_perm)
                (b290_dealloc_nested_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                  cap bufPtr $x23 $pa $sa ((|==> ptsToUninit $slot 0x28) ∗ $R) hnv.2.2.1 hnv.2.2.2.1
                  (Entails.trans (by sep_perm) $hk))))
        · have hslot_recl :
              ((ptsToU64 $slot .full (BitVec.ofNat 64 cap) ∗
                ptsToU64 ($slot + 8#64) .full bufPtr ∗
                ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder pb).pts.length)) ∗
               ptsToU32 ($slot + 0x18#64) .full (pbToProtoPolyDecoder pb).ptsNeeded ∗
               ptsToU32 ($slot + 0x1c#64) .full (pbToProtoPolyDecoder pb).polys ∗
               ptsToU8 ($slot + 0x20#64) .full (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) ∗
               ptsTo ($slot + 0x21#64) .full pad) ⊢ |==> ptsToUninit $slot 0x28 := by
            refine Entails.trans (sepConj_mono (vecHdr_to_uninit $slot (BitVec.ofNat 64 cap) bufPtr _) Entails.rfl) ?_
            refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _)))
            exact polyDecFields_to_uninit $slot (pbToProtoPolyDecoder pb).ptsNeeded
              (pbToProtoPolyDecoder pb).polys (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) pad hpad
          have hpos : (pbToProtoPolyDecoder pb).pts.length ≥ 1 := by
            cases h : (pbToProtoPolyDecoder pb).pts with
            | nil => rw [h] at hlen0; simp at hlen0
            | cons _ _ => simp
          have hcnz : cap ≠ 0 := by have := hnv.2.1; omega
          simp only [hcnz, ite_false, ite_true]
          prog_steps 3
          have hloop : ∀ (xs : List (List (BitVec 8))) (base cur : BitVec 64) (Rf : SepProp)
              (hcur : cur = base + 8#64) (hbnd : base.toNat + xs.length * 24 ≤ 2 ^ 64) (hrem : xs.length ≥ 1),
              (True → ((|==> ptsToUninit base (xs.length * 24)) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24))
                  ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24) ∗
                m.Block bufPtr (cap * 24) ∗ m.Heap $pa $sa ∗ (|==> ptsToUninit $slot 0x28) ∗ Rf) ⊢
                spqrWP 290, [.int .w64 bufPtr, .int .w64 $x23, .int .w64 (BitVec.ofNat 64 cap)]) →
              (SpqrByteVecSliceOwn m.Block base .full xs ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24))
                 ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24) ∗
               m.Block bufPtr (cap * 24) ∗ m.Heap $pa $sa ∗ (|==> ptsToUninit $slot 0x28) ∗ Rf) ⊢
              spqrWP $bHead, [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 $x23,
                .int .w64 (BitVec.ofNat 64 cap), .int .w64 cur] := by
            intro xs base cur Rf hcur hbnd hrem hdoneK
            induction xs generalizing base cur Rf with
            | nil => simp only [List.length_nil] at hrem; omega
            | cons x rest ih =>
              simp only [List.length_cons] at hrem
              sep_rw [byteVecSlice_cons_eq]; sep_rw [spqrByteVecOwn_unfold m.Block base x]
              elim_ex c0; elim_ex p0; elim_pure hc0
              have hcur_sub : cur + 0xfffffffffffffff8#64 = base := by bv_omega
              have hcur_p8 : base + 8#64 = cur := by bv_omega
              prog_steps 10
              refine wp_if_split (fun hcz => ?_) (fun hcz => ?_)
              · have hc0z : c0 = 0 := cap_eq_zero_of_bv_eq hc0.2.2.1 hcz
                subst hc0z; simp only [ite_true]
                refine apply_lhs (by sep_perm) (vecHdr_to_uninit base 0#64 p0 (BitVec.ofNat 64 x.length)) ?_
                polydec_loop_step_tail x rest ih base cur Rf hbnd hrem hdoneK
              · have hc0nz : c0 ≠ 0 := by intro h; subst h; simp at hcz
                simp only [hc0nz, ite_false]
                prog_steps 8
                apply call_void_bupd (xs := [p0, BitVec.ofNat 64 c0, 1#64])
                  (Pre1 := (ptsTo p0 .full x ∗ ptsToUninit (p0 + BitVec.ofNat 64 x.length) (c0 - x.length)) ∗
                    m.Block p0 c0 ∗ m.Heap $pa $sa)
                  (abi := freeBlockNoRefundSpec m.Heap m.Block p0 c0 $pa $sa m.freeStackNeed)
                · sep_frame; exact Entails.rfl
                · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
                  refine Entails.trans (sepConj_mono (byteVec_buf_to_uninit p0 x c0 hc0.2.1 (by omega)) Entails.rfl)
                    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                  exact pure_sepConj_intro_left ⟨rfl, hc0.2.2.2.1⟩ (by sep_perm)
                · dsimp only [cliSpqrSendEnvCtx]; exact ⟨p0, c0, $pa, $sa, rfl⟩
                · rfl
                · dsimp only [freeBlockNoRefundSpec]
                  prog_steps 1
                  refine apply_lhs (by sep_perm)
                    (vecHdr_to_uninit base (BitVec.ofNat 64 c0) p0 (BitVec.ofNat 64 x.length)) ?_
                  polydec_loop_step_tail x rest ih base cur Rf hbnd hrem hdoneK
          refine apply_lhs (by sep_perm) hslot_recl
            (Entails.trans (by sep_perm)
              (hloop (pbToProtoPolyDecoder pb).pts bufPtr (bufPtr + 8#64) $R rfl
                (by have := hnv.2.1; have := hnv.2.2.2.2.2; omega) hpos fun _ => ?_))
          have hmerge : ((|==> ptsToUninit bufPtr ((pbToProtoPolyDecoder pb).pts.length * 24)) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((pbToProtoPolyDecoder pb).pts.length * 24))
                ((cap - (pbToProtoPolyDecoder pb).pts.length) * 24)) ⊢
              |==> ptsToUninit bufPtr (cap * 24) :=
            bupd_merge2 Entails.rfl (bupd_intro _) rfl
              (by have := hnv.2.1; rw [← Nat.add_mul, Nat.add_sub_of_le this])
          have hif : ((|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) =
              (if cap = 0 then emp else (|==> ptsToUninit bufPtr (cap * 24)) ∗ m.Block bufPtr (cap * 24)) := by
            simp [hcnz]
          exact apply_lhs (by sep_perm) hmerge
            (Entails.trans (by sep_rw [hif]; sep_perm)
              (b290_dealloc_nested_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                cap bufPtr $x23 $pa $sa ((|==> ptsToUninit $slot 0x28) ∗ $R) hnv.2.2.1 hnv.2.2.2.1
                (Entails.trans (by sep_perm) $hk)))
  ))

private theorem drop_polydec_b226 (opt : Option PolynomialDecoder) (x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x1350#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full opt ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 226, [.int .w64 x23] := by
  prove_drop_opt_polydec_tail opt, x23 pa sa R, hk (ab 0 + 0x1350#64), 230

private theorem drop_polydec_b270 (opt : Option PolynomialDecoder) (x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full opt ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 270, [.int .w64 x23] := by
  prove_drop_opt_polydec_tail opt, x23 pa sa R, hk (ab 0 + 0x12e8#64), 274

private theorem drop_polydec_b284 (opt : Option PolynomialDecoder) (x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x1338#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full opt ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 284, [.int .w64 x23] := by
  prove_drop_opt_polydec_tail opt, x23 pa sa R, hk (ab 0 + 0x1338#64), 288

private theorem drop_b232_ct1_ack (optCt1 : Option V1State.Unchunked.Ct1Sent)
    (opt : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ (|==> ptsToUninit (ab 0 + 0x1368#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full optCt1 ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full opt ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 232, [.int .w64 x23] := by
  prog_steps 10
  apply call_void (xs := [ab 0 + 0x12e8#64])
    (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x12e8#64) 0x80
      (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full optCt1) pa sa (32 + m.freeStackNeed))
  · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
    apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x12e8#64, optCt1, pa, sa, rfl⟩
  · rfl
  · dsimp only [dropGlueFixedSpec]
    have hk' : ((|==> ptsToUninit (ab 0 + 0x1368#64) 0x28) ∗ m.Heap pa sa ∗
        (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ R)) ⊢ spqrWP 100, [.int .w64 x23] :=
      Entails.trans (by sep_perm) hk
    refine Entails.trans (by sep_perm) ?_
    prove_drop_opt_polydec_tail opt, x23 pa sa (ptsToUninit (ab 0 + 0x12e8#64) 0x80 ∗ R),
      hk' (ab 0 + 0x1368#64), 236

private theorem drop_b246_header_sent (optEnc : Option PolynomialEncoder)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : (ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ (|==> ptsToUninit (ab 0 + 0x1370#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 246, [.int .w64 x23] := by
  prog_steps 10
  apply call_void (xs := [ab 0 + 0x1338#64])
    (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x1338#64) 0x38
      (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc) pa sa (64 + m.freeStackNeed))
  · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
    apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x1338#64, optEnc, pa, sa, rfl⟩
  · rfl
  · dsimp only [dropGlueFixedSpec]
    have hk' : ((|==> ptsToUninit (ab 0 + 0x1370#64) 0x28) ∗ m.Heap pa sa ∗
        (ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ R)) ⊢ spqrWP 100, [.int .w64 x23] :=
      Entails.trans (by sep_perm) hk
    refine Entails.trans (by sep_perm) ?_
    prove_drop_opt_polydec_tail optDec, x23 pa sa (ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗ R),
      hk' (ab 0 + 0x1370#64), 250

private theorem drop_b252_ct1_sampled (optCt1 : Option V1State.Unchunked.Ct1Sent)
    (optEnc : Option PolynomialEncoder) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : (ptsToUninit (ab 0 + 0x12e0#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1360#64) 0x38 ∗
           (|==> ptsToUninit (ab 0 + 0x1398#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full optCt1 ∗
     OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full optEnc ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full optDec ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 252, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23] := by
  prog_steps 10
  apply call_void (xs := [ab 0 + 0x12e0#64])
    (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x12e0#64) 0x80
      (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full optCt1) pa sa (32 + m.freeStackNeed))
  · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
    apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x12e0#64, optCt1, pa, sa, rfl⟩
  · rfl
  · dsimp only [dropGlueFixedSpec]
    prog_steps 10
    apply call_void (xs := [ab 0 + 0x1360#64])
      (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x1360#64) 0x38
        (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full optEnc) pa sa (64 + m.freeStackNeed))
    · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
      apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x1360#64, optEnc, pa, sa, rfl⟩
    · rfl
    · dsimp only [dropGlueFixedSpec]
      have hk' : ((|==> ptsToUninit (ab 0 + 0x1398#64) 0x28) ∗ m.Heap pa sa ∗
          (ptsToUninit (ab 0 + 0x12e0#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1360#64) 0x38 ∗ R)) ⊢
          spqrWP 100, [.int .w64 x23] :=
        Entails.trans (by sep_perm) hk
      refine Entails.trans (by sep_perm) ?_
      prove_drop_opt_polydec_tail optDec, x23 pa sa
        (ptsToUninit (ab 0 + 0x12e0#64) 0x80 ∗ ptsToUninit (ab 0 + 0x1360#64) 0x38 ∗ R),
        hk' (ab 0 + 0x1398#64), 256

/-! ## 3. Straight-Line `Vec` / `Authenticator` Drop Macros (CPS-Joined, Zero Branch Blowup) -/

set_option hygiene false in
local macro "step_drop_loaded_vec_k" pa:ident sa:ident slot:term "," bs:term ","
    cap:ident ptr:ident hc:ident hk:term : tactic =>
  `(tactic| (
    refine wp_if_split (fun hcz => ?_) (fun hcz => ?_)
    · have hcz0 : $cap = 0 := cap_eq_zero_of_bv_eq ($hc).2.2.1 hcz
      subst hcz0; simp only [ite_true]
      exact apply_lhs (by sep_perm)
        (vecHdr_to_uninit $slot 0#64 $ptr (BitVec.ofNat 64 ($bs).length))
        (Entails.trans (by sep_perm) $hk)
    · have hcnz : $cap ≠ 0 := by intro h; subst h; simp at hcz
      simp only [hcnz, ite_false]
      prog_steps 10
      apply call_void_bupd (xs := [$ptr, BitVec.ofNat 64 $cap, 1#64])
        (Pre1 := (ptsTo $ptr .full $bs ∗ ptsToUninit ($ptr + BitVec.ofNat 64 ($bs).length) ($cap - ($bs).length)) ∗
          m.Block $ptr $cap ∗ m.Heap $pa $sa)
        (abi := freeBlockNoRefundSpec m.Heap m.Block $ptr $cap $pa $sa m.freeStackNeed)
      · sep_frame; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono (byteVec_buf_to_uninit $ptr $bs $cap ($hc).2.1 (by omega)) Entails.rfl)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, ($hc).2.2.2.1⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨$ptr, $cap, $pa, $sa, rfl⟩
      · rfl
      · dsimp only [freeBlockNoRefundSpec]
        prog_steps 1
        exact apply_lhs (by sep_perm)
          (vecHdr_to_uninit $slot (BitVec.ofNat 64 $cap) $ptr (BitVec.ofNat 64 ($bs).length))
          (Entails.trans (by sep_perm) $hk)
  ))

set_option hygiene false in
local macro "step_drop_vec_k" pa:ident sa:ident slot:term "," bs:term "," hk:term : tactic =>
  `(tactic| (
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block $slot .full $bs ∗ _) ?_
    sep_rw [spqrByteVecOwn_unfold m.Block $slot $bs]
    elim_ex capV; elim_ex ptrV; elim_pure hcV
    prog_steps 10
    step_drop_loaded_vec_k $pa $sa $slot, $bs, capV ptrV hcV $hk
  ))

set_option hygiene false in
local macro "step_drop_opt_auth_k" pa:ident sa:ident slot:term "," optA:term ","
    bMac:term "," bNext:term "," macArgs:term "," Rrest:term "," hkAfterAuth:term : tactic =>
  `(tactic| (
    refine Entails.trans (by sep_perm : _ ⊢ OptProtoAuthenticatorOwn m.Block $slot .full $optA ∗ _) ?_
    cases $optA:term with
    | none =>
      dsimp only [OptProtoAuthenticatorOwn]
      elim_ex tailA; elim_pure ⟨_, htA⟩
      prog_steps 10
      refine wp_if_split (fun _ => ?_) (fun hbrA => ?_)
      · exact apply_lhs (by sep_perm)
          (optNiche_to_uninit $slot vecNoneNicheWord tailA 40 htA (by omega))
          (Entails.trans (by sep_perm) $hkAfterAuth)
      · exfalso; simp [vecNoneNicheWord] at hbrA
    | some auth =>
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
      elim_pure _
      sep_rw [spqrByteVecOwn_unfold m.Block $slot auth.rootKey]
      elim_ex capR; elim_ex ptrR; elim_pure hcR
      prog_steps 10
      refine wp_if_split (fun hbrA => ?_) (fun _ => ?_)
      · exfalso
        have : BitVec.ofNat 64 capR + 1#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
        exact this (by simpa [beq_iff_eq] using hbrA)
      · have hkMac : ((|==> ptsToUninit $slot 24) ∗
            SpqrByteVecOwn m.Block ($slot + 24#64) .full auth.macKey ∗ m.Heap $pa $sa ∗ $Rrest) ⊢
            spqrWP $bMac, $macArgs := by
          have hkDone : ((|==> ptsToUninit $slot 24) ∗ (|==> ptsToUninit ($slot + 24#64) 24) ∗
              m.Heap $pa $sa ∗ $Rrest) ⊢ spqrWP $bNext, $macArgs := by
            have hm : ((|==> ptsToUninit $slot 24) ∗ (|==> ptsToUninit ($slot + 24#64) 24)) ⊢
                |==> ptsToUninit $slot 48 := bupd_uninit_pair rfl (by decide)
            exact apply_lhs (by sep_perm) hm (Entails.trans (by sep_perm) $hkAfterAuth)
          refine Entails.trans (by sep_perm) ?_
          step_drop_vec_k $pa $sa ($slot + 24#64), auth.macKey, hkDone
        prog_steps 5
        step_drop_loaded_vec_k $pa $sa $slot, auth.rootKey, capR ptrR hcR hkMac
  ))

set_option hygiene false in
/-- Drop glue continuation for `OptPolyEncoderPBOwn` at `slot` (`B210`, `B298`, `B311`). -/
local macro "step_drop_polyenc_glue" slot:term "," optEnc:ident pa:ident sa:ident hk:ident : tactic =>
  `(tactic| (
    prog_steps 10
    apply call_void (xs := [$slot])
      (abi := dropGlueFixedSpec m.Heap $slot 0x38
        (OptPolyEncoderPBOwn m.Block $slot .full $optEnc) $pa $sa (64 + m.freeStackNeed))
    · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
      apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨$slot, $optEnc, $pa, $sa, rfl⟩
    · rfl
    · dsimp only [dropGlueFixedSpec]; prog_steps 1; exact Entails.trans (by sep_perm) $hk
  ))

-- Shape A (`OptUnchunked{KeysUnsampled,NoHeaderReceived,Ct2Sent}PBOwn`, `0x38` B, niche `-2` at `slot`).
set_option hygiene false in
local macro "prove_drop_uc_0vec" pa:ident sa:ident "," slot:term ","
    optU:term "," macBody:tactic "," hk:ident : tactic =>
  `(tactic| (
    cases $optU:term with
    | none =>
      dsimp only [OptUnchunkedKeysUnsampledPBOwn, OptUnchunkedNoHeaderReceivedPBOwn, OptUnchunkedCt2SentPBOwn]
      elim_ex tailU; elim_pure ⟨_, htU⟩
      prog_steps 10
      refine wp_if_split (fun _ => ?_) (fun hbrU => ?_)
      · exact apply_lhs (by sep_perm)
          (optNiche_to_uninit $slot nicheMinus2Word tailU 48 htU (by omega))
          (Entails.trans (by sep_perm) $hk)
      · exfalso; simp [nicheMinus2Word] at hbrU
    | some u =>
      dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn,
                  OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn,
                  OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]
      elim_pure _
      cases hauth : u.auth with
      | none =>
        dsimp only [OptProtoAuthenticatorOwn]
        elim_ex tailA; elim_pure ⟨_, htA⟩
        prog_steps 10
        refine wp_if_split (fun hbrU => ?_) (fun _ => ?_)
        · exfalso; simp [vecNoneNicheWord] at hbrU
        · prog_steps 10
          refine wp_if_split (fun _ => ?_) (fun hbrA => ?_)
          · have hrecl : ((ptsToU64 $slot .full vecNoneNicheWord ∗ ptsTo ($slot + 8#64) .full tailA) ∗
                ptsToU64 ($slot + 0x30#64) .full u.epoch) ⊢ |==> ptsToUninit $slot 0x38 :=
              bupd_merge2 (optNiche_to_uninit $slot vecNoneNicheWord tailA 40 htA (by omega))
                (ptsToU64_to_uninit ($slot + 0x30#64) u.epoch) rfl (by decide)
            exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) $hk)
          · exfalso; simp [vecNoneNicheWord] at hbrA
      | some auth =>
        dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        elim_pure _
        sep_rw [spqrByteVecOwn_unfold m.Block $slot auth.rootKey]
        elim_ex capR; elim_ex ptrR; elim_pure hcR
        prog_steps 10
        refine wp_if_split (fun hbrU => ?_) (fun _ => ?_)
        · exfalso
          have : BitVec.ofNat 64 capR + 2#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
          exact this (by simpa [beq_iff_eq] using hbrU)
        · prog_steps 10
          refine wp_if_split (fun hbrA => ?_) (fun _ => ?_)
          · exfalso
            have : BitVec.ofNat 64 capR + 1#64 ≠ 0#64 := by have := hcR.2.2.1; bv_omega
            exact this (by simpa [beq_iff_eq] using hbrA)
          · $macBody
            prog_steps 5
            step_drop_loaded_vec_k $pa $sa $slot, auth.rootKey, capR ptrR hcR hkMac
  ))

private theorem drop_b258_keys_unsampled (opt : Option V1State.Unchunked.KeysUnsampled)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x38) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full opt ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 258, [.int .w64 x23] := by
  prove_drop_uc_0vec pa sa, (ab 0 + 0x12e8#64), opt, (
    have hkMac : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
        SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 24#64) .full auth.macKey ∗
        ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 262, [.int .w64 x23] := by
      refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 24#64) .full auth.macKey ∗ _) ?_
      sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e8#64 + 24#64) auth.macKey]
      elim_ex capM; elim_ex ptrM; elim_pure hcM
      prog_steps 10
      refine wp_if_split (fun hczM => ?_) (fun hczM => ?_)
      · have hcz0 : capM = 0 := cap_eq_zero_of_bv_eq hcM.2.2.1 hczM
        subst hcz0; simp only [ite_true]
        have hrecl : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
            (ptsToU64 (ab 0 + 0x12e8#64 + 24#64) .full 0#64 ∗
             ptsToU64 (ab 0 + 0x12e8#64 + 24#64 + 8#64) .full ptrM ∗
             ptsToU64 (ab 0 + 0x12e8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 auth.macKey.length)) ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch) ⊢ |==> ptsToUninit (ab 0 + 0x12e8#64) 0x38 :=
          bupd_merge3 Entails.rfl
            (vecHdr_to_uninit (ab 0 + 0x12e8#64 + 24#64) 0#64 ptrM (BitVec.ofNat 64 auth.macKey.length))
            (ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x30#64) u.epoch) rfl rfl (by decide)
        exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) hk)
      · have hcnz : capM ≠ 0 := by intro h; subst h; simp at hczM
        simp only [hcnz, ite_false]
        prog_steps 3
        have hrecl : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
            (ptsToU64 (ab 0 + 0x12e8#64 + 24#64) .full (BitVec.ofNat 64 capM) ∗
             ptsToU64 (ab 0 + 0x12e8#64 + 24#64 + 8#64) .full ptrM ∗
             ptsToU64 (ab 0 + 0x12e8#64 + 24#64 + 16#64) .full (BitVec.ofNat 64 auth.macKey.length)) ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch) ⊢ |==> ptsToUninit (ab 0 + 0x12e8#64) 0x38 :=
          bupd_merge3 Entails.rfl
            (vecHdr_to_uninit (ab 0 + 0x12e8#64 + 24#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 auth.macKey.length))
            (ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x30#64) u.epoch) rfl rfl (by decide)
        exact apply_lhs (by sep_perm) hrecl
          (Entails.trans (by sep_perm)
            (b98_dealloc_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
              ptrM capM x23 pa sa
              (ptsTo ptrM .full auth.macKey ∗ ptsToUninit (ptrM + BitVec.ofNat 64 auth.macKey.length) (capM - auth.macKey.length))
              ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x38) ∗ R) hcM.2.2.2.1
              (byteVec_buf_to_uninit ptrM auth.macKey capM hcM.2.1 (by omega))
              (Entails.trans (by sep_perm) hk)))
  ), hk

set_option hygiene false in
local macro "prove_drop_uc_0vec_std" x23:ident pa:ident sa:ident R:term "," slot:term ","
    optU:term "," bMac:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| prove_drop_uc_0vec $pa $sa, $slot, $optU, (
      have hkMac : ((|==> ptsToUninit $slot 24) ∗
          SpqrByteVecOwn m.Block ($slot + 24#64) .full auth.macKey ∗
          ptsToU64 ($slot + 0x30#64) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
          spqrWP $bMac, [.int .w64 $x23] := by
        have hkDone : ((|==> ptsToUninit $slot 24) ∗ (|==> ptsToUninit ($slot + 24#64) 24) ∗
            ptsToU64 ($slot + 0x30#64) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
            spqrWP $bNext, [.int .w64 $x23] := by
          have hrecl : ((|==> ptsToUninit $slot 24) ∗ (|==> ptsToUninit ($slot + 24#64) 24) ∗
              ptsToU64 ($slot + 0x30#64) .full u.epoch) ⊢ |==> ptsToUninit $slot 0x38 :=
            bupd_merge3 Entails.rfl Entails.rfl (ptsToU64_to_uninit ($slot + 0x30#64) u.epoch) rfl rfl (by decide)
          exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) $hk)
        refine Entails.trans (by sep_perm) ?_
        step_drop_vec_k $pa $sa ($slot + 24#64), auth.macKey, hkDone
    ), $hk)

private theorem drop_b264_no_hdr_recvd (optU : Option V1State.Unchunked.NoHeaderReceived)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x28) ∗ (|==> ptsToUninit (ab 0 + 0x1310#64) 0x38) ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optDec ∗
     OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full optU ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 264, [.int .w64 x23] := by
  have hk270 := drop_polydec_b270 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optDec x23 pa sa
    ((|==> ptsToUninit (ab 0 + 0x1310#64) 0x38) ∗ R) (Entails.trans (by sep_perm) hk)
  refine Entails.trans (by sep_perm : _ ⊢ OptUnchunkedNoHeaderReceivedPBOwn m.Block (ab 0 + 0x1310#64) .full optU ∗ _) ?_
  prove_drop_uc_0vec_std x23 pa sa (OptPolyDecoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optDec ∗ R),
    (ab 0 + 0x1310#64), optU, 268, 270, hk270

private theorem drop_b292_ct2_sampled (optEnc : Option PolynomialEncoder)
    (optU : Option V1State.Unchunked.Ct2Sent) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : (ptsToUninit (ab 0 + 0x12e8#64) 0x38 ∗ (|==> ptsToUninit (ab 0 + 0x1320#64) 0x38) ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗
     OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full optU ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 292, [.int .w64 x23] := by
  have hk298 : ((|==> ptsToUninit (ab 0 + 0x1320#64) 0x38) ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 298, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23] := by
    step_drop_polyenc_glue (ab 0 + 0x12e8#64), optEnc pa sa hk
  refine Entails.trans (by sep_perm : _ ⊢ OptUnchunkedCt2SentPBOwn m.Block (ab 0 + 0x1320#64) .full optU ∗ _) ?_
  prove_drop_uc_0vec pa sa, (ab 0 + 0x1320#64), optU, (
      have hkMac : ((|==> ptsToUninit (ab 0 + 0x1320#64) 24) ∗
          SpqrByteVecOwn m.Block (ab 0 + 0x1320#64 + 24#64) .full auth.macKey ∗
          ptsToU64 (ab 0 + 0x1320#64 + 0x30#64) .full u.epoch ∗ m.Heap pa sa ∗
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗ R)) ⊢
          spqrWP 296, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23] := by
        have hkDone : ((|==> ptsToUninit (ab 0 + 0x1320#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x1320#64 + 24#64) 24) ∗
            ptsToU64 (ab 0 + 0x1320#64 + 0x30#64) .full u.epoch ∗ m.Heap pa sa ∗
            (OptPolyEncoderPBOwn m.Block (ab 0 + 0x12e8#64) .full optEnc ∗ R)) ⊢
            spqrWP 298, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23] := by
          have hrecl : ((|==> ptsToUninit (ab 0 + 0x1320#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x1320#64 + 24#64) 24) ∗
              ptsToU64 (ab 0 + 0x1320#64 + 0x30#64) .full u.epoch) ⊢
              |==> ptsToUninit (ab 0 + 0x1320#64) 0x38 :=
            bupd_merge3 Entails.rfl Entails.rfl (ptsToU64_to_uninit (ab 0 + 0x1320#64 + 0x30#64) u.epoch) rfl rfl (by decide)
          exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) hk298)
        refine Entails.trans (by sep_perm) ?_
        step_drop_vec_k pa sa (ab 0 + 0x1320#64 + 24#64), auth.macKey, hkDone
    ), hk298

-- Unfolded `SpqrByteVecOwn` at `ab 0 + 0x12e8` after loading `cap0` / `ptr0`.
set_option hygiene false in
local macro "LoadedVec0" bs:term : term =>
  `(ptsToU64 (ab 0 + 0x12e8#64) .full (BitVec.ofNat 64 cap0) ∗
    ptsToU64 (ab 0 + 0x12e8#64 + 8#64) .full ptr0 ∗
    ptsToU64 (ab 0 + 0x12e8#64 + 16#64) .full (BitVec.ofNat 64 ($bs).length) ∗
    (if cap0 = 0 then emp else ptsTo ptr0 .full ($bs) ∗
      (ptsToUninit (ptr0 + BitVec.ofNat 64 ($bs).length) (cap0 - ($bs).length) ∗ m.Block ptr0 cap0)))

-- Unified drop for `OptUnchunked*` with `n ≥ 1` leading byte vecs (`0x50` / `0x68` / `0x80` B at `0x12e8`).
set_option hygiene false in
local macro "prove_drop_uc_nvec" x23:ident pa:ident sa:ident R:term "," optU:term ","
    tailSz:term "," v0:ident "," authOff:term "," epOff:term "," bMac:term "," bV0:term ","
    midVecs:term "," afterV0:tactic "," hk:ident : tactic =>
  `(tactic| (
    cases $optU:term with
    | none =>
      dsimp only [OptUnchunkedEkSentPBOwn, OptUnchunkedHeaderReceivedPBOwn,
                  OptUnchunkedHeaderSentPBOwn, OptUnchunkedEkSentCt1ReceivedPBOwn,
                  OptUnchunkedCt1SentEkReceivedPBOwn]
      elim_ex tailU; elim_pure ⟨_, htU⟩
      prog_steps 10
      refine wp_if_split (fun _ => ?_) (fun hbrU => ?_)
      · exact apply_lhs (by sep_perm)
          (optNiche_to_uninit (ab 0 + 0x12e8#64) vecNoneNicheWord tailU $tailSz htU (by omega))
          (Entails.trans (by sep_perm) $hk)
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn,
                  OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn,
                  OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn,
                  OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn,
                  OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]
      elim_pure _
      sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e8#64) u.$v0]
      elim_ex cap0; elim_ex ptr0; elim_pure hc0
      prog_steps 10
      refine wp_if_split (fun hbrU => ?_) (fun _ => ?_)
      · exfalso
        have : BitVec.ofNat 64 cap0 + 1#64 ≠ 0#64 := by have := hc0.2.2.1; bv_omega
        exact this (by simpa [beq_iff_eq] using hbrU)
      · $afterV0
        have hkV0 : ((LoadedVec0 (u.$v0)) ∗ $midVecs ∗ (|==> ptsToUninit (ab 0 + 0x12e8#64 + $authOff) 48) ∗
            ptsToU64 (ab 0 + 0x12e8#64 + $epOff) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
            spqrWP $bV0, [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 $x23] := by
          prog_steps 5
          step_drop_loaded_vec_k $pa $sa (ab 0 + 0x12e8#64), u.$v0, cap0 ptr0 hc0 hkAfterV0
        refine Entails.trans (by sep_perm) ?_
        step_drop_opt_auth_k $pa $sa (ab 0 + 0x12e8#64 + $authOff), u.auth, $bMac, $bV0,
          [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 $x23],
          ((LoadedVec0 (u.$v0)) ∗ $midVecs ∗ ptsToU64 (ab 0 + 0x12e8#64 + $epOff) .full u.epoch ∗ $R), hkV0
  ))

-- Shape B (`OptUnchunked{EkSent,HeaderReceived}PBOwn`, `0x50` B at `0x12e8`).
set_option hygiene false in
local macro "prove_drop_uc_1vec" x23:ident pa:ident sa:ident R:term "," optU:term ","
    v0:ident bMac:term "," bV0:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| prove_drop_uc_nvec $x23 $pa $sa $R, $optU, 72, $v0, 0x18#64, 0x48#64, $bMac, $bV0, emp, (
      have hkAfterV0 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗ emp ∗
          (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 48) ∗
          ptsToU64 (ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
          spqrWP $bNext, [.int .w64 $x23] := by
        have hrecl : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 48) ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch) ⊢
            |==> ptsToUninit (ab 0 + 0x12e8#64) 0x50 :=
          bupd_merge3 Entails.rfl Entails.rfl (ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x48#64) u.epoch)
            rfl rfl (by decide)
        exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) $hk)
    ), $hk)

private theorem drop_b238_header_sent (optU : Option V1State.Unchunked.EkSent)
    (optEnc : Option PolynomialEncoder) (optDec : Option PolynomialDecoder)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x50) ∗ ptsToUninit (ab 0 + 0x1338#64) 0x38 ∗
           (|==> ptsToUninit (ab 0 + 0x1370#64) 0x28) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 238, [.int .w64 x23] := by
  have hk246 := drop_b246_header_sent pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optEnc optDec x23 pa sa
    ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x50) ∗ R) (Entails.trans (by sep_perm) hk)
  prove_drop_uc_1vec x23 pa sa
    (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full optEnc ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full optDec ∗ R),
    optU, dk 242, 244, 246, hk246

private theorem drop_b276_header_recvd (optU : Option V1State.Unchunked.HeaderReceived)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x50) ∗ (|==> ptsToUninit (ab 0 + 0x1338#64) 0x28) ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full optDec ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 276, [.int .w64 x23] := by
  have hk284 := drop_polydec_b284 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optDec x23 pa sa
    ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x50) ∗ R) (Entails.trans (by sep_perm) hk)
  prove_drop_uc_1vec x23 pa sa (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full optDec ∗ R),
    optU, hdr 280, 282, 284, hk284

-- Shape C (`OptUnchunked{HeaderSent,EkSentCt1Received}PBOwn`, `0x68` B at `0x12e8`).
set_option hygiene false in
local macro "prove_drop_uc_2vec" x23:ident pa:ident sa:ident R:term "," optU:term ","
    v0:ident v1:ident bMac:term "," bV0:term "," bV1:term "," bNext:term "," hk:ident : tactic =>
  `(tactic| prove_drop_uc_nvec $x23 $pa $sa $R, $optU, 96, $v0, 0x30#64, 0x60#64, $bMac, $bV0,
      (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.$v1), (
      have hkAfterV0 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
          SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.$v1 ∗
          (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 48) ∗
          ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
          spqrWP $bV1, [.int .w64 $x23] := by
        have hkDone : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 48) ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch ∗ m.Heap $pa $sa ∗ $R) ⊢
            spqrWP $bNext, [.int .w64 $x23] := by
          have hrecl : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 48) ∗
              ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch) ⊢
              |==> ptsToUninit (ab 0 + 0x12e8#64) 0x68 :=
            bupd_merge4 Entails.rfl Entails.rfl Entails.rfl
              (ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x60#64) u.epoch) rfl rfl rfl (by decide)
          exact apply_lhs (by sep_perm) hrecl (Entails.trans (by sep_perm) $hk)
        refine Entails.trans (by sep_perm) ?_
        step_drop_vec_k $pa $sa (ab 0 + 0x12e8#64 + 0x18#64), u.$v1, hkDone
    ), $hk)

private theorem drop_b200_keys_sampled (optU : Option V1State.Unchunked.HeaderSent)
    (optEnc : Option PolynomialEncoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗ ptsToUninit (ab 0 + 0x1350#64) 0x38 ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 200, [.int .w64 x23] := by
  have hk210 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 210, [.int .w64 x23] := by
    step_drop_polyenc_glue (ab 0 + 0x1350#64), optEnc pa sa hk
  prove_drop_uc_2vec x23 pa sa (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ R),
    optU, ek dk 204, 206, 208, 210, hk210

private theorem drop_b200_ct1_recvd (optU : Option V1State.Unchunked.EkSentCt1Received)
    (optEnc : Option PolynomialEncoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗ ptsToUninit (ab 0 + 0x1350#64) 0x38 ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 200, [.int .w64 x23] := by
  have hk210 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 210, [.int .w64 x23] := by
    step_drop_polyenc_glue (ab 0 + 0x1350#64), optEnc pa sa hk
  prove_drop_uc_2vec x23 pa sa (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full optEnc ∗ R),
    optU, dk ct1 204, 206, 208, 210, hk210

private theorem drop_b216_ek_sent_ct1_recvd (optU : Option V1State.Unchunked.EkSentCt1Received)
    (optDec : Option PolynomialDecoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗ (|==> ptsToUninit (ab 0 + 0x1350#64) 0x28) ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full optDec ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 216, [.int .w64 x23] := by
  have hk226 := drop_polydec_b226 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ optDec x23 pa sa
    ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x68) ∗ R) (Entails.trans (by sep_perm) hk)
  prove_drop_uc_2vec x23 pa sa (OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full optDec ∗ R),
    optU, dk ct1 220, 222, 224, 226, hk226

private theorem drop_b299_ek_recvd_ct1_sampled (optU : Option V1State.Unchunked.Ct1SentEkReceived)
    (optEnc : Option PolynomialEncoder) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x80) ∗ ptsToUninit (ab 0 + 0x1368#64) 0x38 ∗
           m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptUnchunkedCt1SentEkReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full optU ∗
     OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 299, [.int .w64 x23] := by
  have hk311 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 0x80) ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 311, [.int .w64 x23] := by
    step_drop_polyenc_glue (ab 0 + 0x1368#64), optEnc pa sa hk
  prove_drop_uc_nvec x23 pa sa (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ R),
    optU, 120, es, 0x48#64, 0x78#64, 303, 305,
    (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
     SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1), (
      have hk309 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
          (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24) ∗
          SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
          (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48) ∗ m.Heap pa sa ∗
          ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ R) ⊢
          spqrWP 309, [.int .w64 x23] := by
        have hkDone : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 24) ∗
            (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48) ∗
            m.Heap pa sa ∗ ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ R) ⊢
            spqrWP 311, [.int .w64 x23] := by
          have hrecl : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x18#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x30#64) 24) ∗
              (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48)) ⊢
              |==> ptsToUninit (ab 0 + 0x12e8#64) 120 :=
            bupd_merge4 Entails.rfl Entails.rfl Entails.rfl Entails.rfl rfl rfl rfl (by decide)
          have hrecl2 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 120) ∗
              ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch) ⊢
              |==> ptsToUninit (ab 0 + 0x12e8#64) 0x80 :=
            bupd_merge2 Entails.rfl (ptsToU64_to_uninit (ab 0 + 0x12e8#64 + 0x78#64) u.epoch) rfl (by decide)
          exact apply_lhs (by sep_perm) hrecl
            (apply_lhs (by sep_perm) hrecl2 (Entails.trans (by sep_perm) hk311))
        refine Entails.trans (by sep_perm) ?_
        step_drop_vec_k pa sa (ab 0 + 0x12e8#64 + 0x30#64), u.ct1, hkDone
      have hkAfterV0 : ((|==> ptsToUninit (ab 0 + 0x12e8#64) 24) ∗
          (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ek ∗
           SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1) ∗
          (|==> ptsToUninit (ab 0 + 0x12e8#64 + 0x48#64) 48) ∗
          ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch ∗ m.Heap pa sa ∗
          OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full optEnc ∗ R) ⊢
          spqrWP 307, [.int .w64 x23] := by
        refine Entails.trans (by sep_perm) ?_
        step_drop_vec_k pa sa (ab 0 + 0x12e8#64 + 0x18#64), u.ek, hk309
    ), hk311

/-! ## 4. Top-Level `PqRatchetState` Drop (`B197..B199`, `B193..B196`) & `B187..B192` Packing -/

set_option hygiene false in
local macro "def_b199_arm" nm:ident "," idx:term "," tgt:term "," tgtArgs:term : command =>
  `(private theorem $nm (dqJt : Dfrac) (x23 : BitVec 64) (R : SepProp)
      (hk : (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
        spqrWP $tgt, $tgtArgs) :
      (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
        spqrWP 199, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23, .int .w64 $idx] := by
    prog_steps_block
    exact hk)

def_b199_arm b199_arm_0, 0#64, 258, [.int .w64 x23]
def_b199_arm b199_arm_1, 1#64, 200, [.int .w64 x23]
def_b199_arm b199_arm_2, 2#64, 238, [.int .w64 x23]
def_b199_arm b199_arm_3, 3#64, 200, [.int .w64 x23]
def_b199_arm b199_arm_4, 4#64, 216, [.int .w64 x23]
def_b199_arm b199_arm_5, 5#64, 264, [.int .w64 x23]
def_b199_arm b199_arm_6, 6#64, 276, [.int .w64 x23]
def_b199_arm b199_arm_7, 7#64, 252, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23]
def_b199_arm b199_arm_8, 8#64, 299, [.int .w64 x23]
def_b199_arm b199_arm_9, 9#64, 232, [.int .w64 x23]

set_option hygiene false in
/-- Step a standard tagged `V1State` variant in `b197_drop_v1_state_ok` (9 of 11 arms). -/
local macro "step_b199_drop_arm" tag:term "," b199Arm:ident ","
    tailOff:term "," tailSz:term "," bodySz:term "," bodyOwn:term "," dropCall:term ","
    mergeBody:tactic "," hk:ident : tactic =>
  `(tactic| (
    dsimp only []
    elim_ex tail; elim_pure ⟨_, htl⟩
    prog_steps 8
    refine wp_if_split ?_ (fun _ => ?_)
    · intro hbr; exfalso; revert hbr; decide
    prog_steps 3
    refine Entails.trans (by sep_perm)
      ($b199Arm pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt x23 _ ?_)
    refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x12e0#64) $tag) ?_
    refine apply_lhs (by sep_perm) (ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + $tailOff) tail $tailSz htl) ?_
    dsimp only [$bodyOwn:term]
    try (refine Entails.trans (by sep_perm : _ ⊢ ⌜_⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_))
    refine Entails.trans (by simp only [BitVec.add_assoc]; sep_perm) ($dropCall ?_)
    $mergeBody
    have hm := bupd_merge_tag_tail (p := ab 0 + 0x12e0#64) (p1 := ab 0 + 0x12e8#64)
      (p2 := ab 0 + 0x12e0#64 + $tailOff) (bodySz := $bodySz) (tailSz := $tailSz)
      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]) (by decide)
    simp only [← BitVec.add_assoc]
    exact apply_lhs (by sep_perm) hm (Entails.trans (by sep_perm) $hk)
  ))

set_option maxHeartbeats 800000 in
/-- `B197..B199`: drops `OptPqRatchetInnerPBOwn` (`0xe0` B at `ab 0 + 0x12e0`), joining `B100`. -/
theorem b197_drop_v1_state_ok (dqJt : Dfrac) (optInner : Option PqRatchetState.Inner)
    (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x12e0#64) 0xe0) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full optInner ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 197, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23] := by
  cases optInner with
  | none =>
    dsimp only [OptPqRatchetInnerPBOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htl⟩ => ?_
    prog_steps 10
    rw [show (nicheMinus3Word + 3#64 : BitVec 64).ult 2#64 = true by decide]
    simp only [ite_true]
    exact apply_lhs (by sep_perm)
      (optNiche_to_uninit (ab 0 + 0x12e0#64) nicheMinus3Word tail 216 htl (by omega))
      (Entails.trans (by sep_perm) hk)
  | some inner =>
    cases inner with
    | v1 v1s =>
      dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
      cases hst : v1s.innerState with
      | none =>
        dsimp only []
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htl⟩ => ?_
        prog_steps 10
        rw [show (nicheMinus2Word + 3#64 : BitVec 64).ult 2#64 = true by decide]
        simp only [ite_true]
        exact apply_lhs (by sep_perm)
          (optNiche_to_uninit (ab 0 + 0x12e0#64) nicheMinus2Word tail 216 htl (by omega))
          (Entails.trans (by sep_perm) hk)
      | some variant =>
        cases variant with
        | keysUnsampled v =>
          step_b199_drop_arm 0x8000000000000000#64, b199_arm_0, 0x40#64, 160, 0x38,
            ChunkedKeysUnsampledPBOwn,
            (drop_b258_keys_unsampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc x23 pa sa _),
            (refine Entails.trans Entails.rfl ?_), hk
        | keysSampled v =>
          step_b199_drop_arm 0x8000000000000001#64, b199_arm_1, 0xa8#64, 56, 0xa0,
            ChunkedKeysSampledPBOwn,
            (drop_b200_keys_sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.sendingHdr x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1350#64) (n1 := 0x68) (n2 := 0x38) (tot := 0xa0)
               Entails.rfl (bupd_intro _) (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | headerSent v =>
          step_b199_drop_arm 0x8000000000000002#64, b199_arm_2, 0xb8#64, 40, 0xb0,
            ChunkedHeaderSentPBOwn,
            (drop_b238_header_sent pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.sendingEk v.receivingCt1 x23 pa sa _),
            (have hb := bupd_merge3 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1338#64) (a3 := ab 0 + 0x1370#64)
               (n1 := 0x50) (n2 := 0x38) (n3 := 0x28) (tot := 0xb0)
               Entails.rfl (bupd_intro _) Entails.rfl
               (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | ct1Received v =>
          step_b199_drop_arm 0x8000000000000003#64, b199_arm_3, 0xa8#64, 56, 0xa0,
            ChunkedCt1ReceivedPBOwn,
            (drop_b200_ct1_recvd pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.sendingEk x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1350#64) (n1 := 0x68) (n2 := 0x38) (tot := 0xa0)
               Entails.rfl (bupd_intro _) (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | ekSentCt1Received v =>
          step_b199_drop_arm 0x8000000000000004#64, b199_arm_4, 0x98#64, 72, 0x90,
            ChunkedEkSentCt1ReceivedPBOwn,
            (drop_b216_ek_sent_ct1_recvd pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.receivingCt2 x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1350#64) (n1 := 0x68) (n2 := 0x28) (tot := 0x90)
               Entails.rfl Entails.rfl (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | noHeaderReceived v =>
          step_b199_drop_arm 0x8000000000000005#64, b199_arm_5, 0x68#64, 120, 0x60,
            ChunkedNoHeaderReceivedPBOwn,
            (drop_b264_no_hdr_recvd pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.receivingHdr x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1310#64) (n1 := 0x28) (n2 := 0x38) (tot := 0x60)
               Entails.rfl Entails.rfl (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | headerReceived v =>
          step_b199_drop_arm 0x8000000000000006#64, b199_arm_6, 0x80#64, 96, 0x78,
            ChunkedHeaderReceivedPBOwn,
            (drop_b276_header_recvd pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.receivingEk x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1338#64) (n1 := 0x50) (n2 := 0x28) (tot := 0x78)
               Entails.rfl Entails.rfl (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | ct1Sampled v =>
          dsimp only [ChunkedCt1SampledPBOwn]
          elim_pure _
          cases huc : v.uc with
          | none =>
            dsimp only [OptUnchunkedCt1SentPBOwn]
            elim_ex tail; elim_pure ⟨hbnd, htl⟩
            prog_steps 8
            rw [show (vecNoneNicheWord + 3#64 : BitVec 64).ult 2#64 = false by decide]
            simp only [Bool.false_eq_true, ite_false]
            prog_steps 10
            rw [show (if (vecNoneNicheWord ^^^ 0x8000000000000000#64 : BitVec 64).ult 11#64 = true
                  then vecNoneNicheWord ^^^ 0x8000000000000000#64 else 7#64) = 7#64 by decide,
                show (9#64 : BitVec 64).ult 7#64 = false by decide]
            simp only [Bool.false_eq_true, ite_false]
            refine Entails.trans (by sep_perm)
              (b199_arm_7 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt x23 _ ?_)
            have hrepack : (ptsToU64 (ab 0 + 0x12e0#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 0x12e0#64 + 8#64) .full tail) ⊢
                OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full none := by
              unfold OptUnchunkedCt1SentPBOwn
              refine Entails.trans ?_ (sepExists_intro _ tail)
              exact pure_sepConj_intro_left ⟨hbnd, htl⟩ Entails.rfl
            sep_rw [hrepack]
            refine Entails.trans (by simp only [BitVec.add_assoc]; sep_perm)
              (drop_b252_ct1_sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ none v.sendingCt1 v.receivingEk x23 pa sa
                (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
            have hb := bupd_merge3 (a1 := ab 0 + 0x12e0#64) (a2 := ab 0 + 0x1360#64) (a3 := ab 0 + 0x1398#64)
              (n1 := 0x80) (n2 := 0x38) (n3 := 0x28) (tot := 0xe0)
              (bupd_intro _) (bupd_intro _) Entails.rfl
              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
            exact apply_lhs (by sep_perm) hb (Entails.trans (by sep_perm) hk)
          | some u =>
            dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
            elim_pure hbu
            sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12e0#64) u.hdr]
            elim_ex cap0; elim_ex ptr0; elim_pure hc0
            prog_steps 10
            refine wp_if_split (fun hbr1 => ?_) (fun _ => ?_)
            · exfalso
              simp [BitVec.ult_eq_decide] at hbr1
              have := hc0.2.2.1; omega
            · prog_steps 10
              have hnotlt : ¬ (BitVec.ofNat 64 cap0 ^^^ 0x8000000000000000#64 < 0xb#64) :=
                xor_msb_ge_of_lt cap0 hc0.2.2.1
              have hult : BitVec.ult (BitVec.ofNat 64 cap0 ^^^ 0x8000000000000000#64) 11#64 = false := by
                rw [BitVec.ult_eq_decide]; exact decide_eq_false hnotlt
              rw [hult]
              simp only [Bool.false_eq_true, ite_false]
              rw [show (9#64 : BitVec 64).ult 7#64 = false by decide]
              simp only [Bool.false_eq_true, ite_false]
              refine Entails.trans (by sep_perm)
                (b199_arm_7 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt x23 _ ?_)
              have hhdr := pack_spqrByteVecOwn m.Block (ab 0 + 0x12e0#64) ptr0 cap0 u.hdr hc0
              have hrepack : (SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64) .full u.hdr ∗
                  SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64 + 0x18#64) .full u.es ∗
                  SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64 + 0x30#64) .full u.ct1 ∗
                  OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e0#64 + 0x48#64) .full u.auth ∗
                  ptsToU64 (ab 0 + 0x12e0#64 + 0x78#64) .full u.epoch) ⊢
                  OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full (some u) := by
                unfold OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
                exact pure_sepConj_intro_left hbu Entails.rfl
              sep_rw [hhdr]; sep_rw [hrepack]
              refine Entails.trans (by simp only [BitVec.add_assoc]; sep_perm)
                (drop_b252_ct1_sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ (some u) v.sendingCt1 v.receivingEk x23 pa sa
                  (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ?_)
              have hb := bupd_merge3 (a1 := ab 0 + 0x12e0#64) (a2 := ab 0 + 0x1360#64) (a3 := ab 0 + 0x1398#64)
                (n1 := 0x80) (n2 := 0x38) (n3 := 0x28) (tot := 0xe0)
                (bupd_intro _) (bupd_intro _) Entails.rfl
                (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
              exact apply_lhs (by sep_perm) hb (Entails.trans (by sep_perm) hk)
        | ekReceivedCt1Sampled v =>
          step_b199_drop_arm 0x8000000000000008#64, b199_arm_8, 0xc0#64, 32, 0xb8,
            ChunkedEkReceivedCt1SampledPBOwn,
            (drop_b299_ek_recvd_ct1_sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.sendingCt1 x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1368#64) (n1 := 0x80) (n2 := 0x38) (tot := 0xb8)
               Entails.rfl (bupd_intro _) (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | ct1Acknowledged v =>
          step_b199_drop_arm 0x8000000000000009#64, b199_arm_9, 0xb0#64, 48, 0xa8,
            ChunkedCt1AcknowledgedPBOwn,
            (drop_b232_ct1_ack pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.uc v.receivingEk x23 pa sa _),
            (have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1368#64) (n1 := 0x80) (n2 := 0x28) (tot := 0xa8)
               (bupd_intro _) Entails.rfl (by simp only [BitVec.add_assoc]; rfl) (by decide)
             refine apply_lhs (by sep_perm) hb ?_), hk
        | ct2Sampled v =>
          dsimp only []
          elim_ex tail; elim_pure ⟨_, htl⟩
          prog_steps 8
          refine wp_if_split ?_ (fun _ => ?_)
          · intro hbr; exfalso; revert hbr; decide
          prog_steps 3
          refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x12e0#64) 0x800000000000000a#64) ?_
          refine apply_lhs (by sep_perm) (ptsTo_full_to_uninit_len (ab 0 + 0x12e0#64 + 0x78#64) tail 104 htl) ?_
          dsimp only [ChunkedCt2SampledPBOwn]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e0#64 + 8#64).toNat + 112 ≤ 2 ^ 64⌝ ∗ _)
            (pure_sepConj_elim_left fun _ => ?_)
          refine Entails.trans (by simp only [BitVec.add_assoc]; sep_perm)
            (drop_b292_ct2_sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ v.sendingCt2 v.uc x23 pa sa _ ?_)
          have hb := bupd_merge2 (a1 := ab 0 + 0x12e8#64) (a2 := ab 0 + 0x1320#64) (n1 := 0x38) (n2 := 0x38) (tot := 0x70)
            (bupd_intro _) Entails.rfl (by simp only [BitVec.add_assoc]; rfl) (by decide)
          have hm := bupd_merge_tag_tail (p := ab 0 + 0x12e0#64) (p1 := ab 0 + 0x12e8#64)
            (p2 := ab 0 + 0x12e0#64 + 0x78#64) (bodySz := 0x70) (tailSz := 104)
            (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]) (by decide)
          simp only [← BitVec.add_assoc]
          refine apply_lhs (by sep_perm) hb ?_
          exact apply_lhs (by sep_perm) hm (Entails.trans (by sep_perm) hk)

/-- `B193..B196`: drops `PqRatchetStatePBOwn` (`0x160` B at `ab 0 + 0x1260`), joining `B100`. -/
theorem b193_drop_pq_state_ok (dqJt : Dfrac) (st : PqRatchetState) (chainCap x23 : BitVec 64)
    (hchain : (chainCap + 1#64 == 0#64) = st.chain.isNone) (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x1260#64) 0x160) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full st ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 193, [.int .w64 x23, .int .w64 chainCap] := by
  have h195 : ∀ (P0 : SepProp),
      (P0 ⊢ ((|==> ptsToUninit (ab 0 + 0x1260#64) 0x30) ∗
             OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
             OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
             ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) →
      P0 ⊢ spqrWP 195, [.int .w64 (ab 0 + 0x1260#64), .int .w64 x23, .int .w64 chainCap] := by
    intro P0 hP0; refine Entails.trans hP0 ?_
    have hk197 := b197_drop_v1_state_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt st.inner x23 pa sa
      ((|==> ptsToUninit (ab 0 + 0x1260#64) 0x30) ∗ (|==> ptsToUninit (ab 0 + 0x1290#64) 0x50) ∗ R) ?_
    · cases hch : st.chain with
      | none =>
        rw [hch] at hchain; simp only [Option.isNone_none] at hchain
        refine Entails.trans (by sep_perm : _ ⊢ OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full none ∗ _) ?_
        dsimp only [OptChainPBOwn]
        elim_ex tailC; elim_pure ⟨_, htC⟩
        prog_steps 10
        refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
        · exact apply_lhs (by sep_perm)
            (optNiche_to_uninit (ab 0 + 0x1290#64) vecNoneNicheWord tailC 72 htC (by omega))
            (Entails.trans (by sep_perm) hk197)
        · exfalso; rw [hchain] at hbr; cases hbr
      | some ch =>
        rw [hch] at hchain; simp only [Option.isNone_some] at hchain
        dsimp only [OptChainPBOwn]
        prog_steps 10
        refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
        · exfalso; rw [hchain] at hbr; cases hbr
        · prog_steps 5
          apply call_void (xs := [ab 0 + 0x1290#64])
            (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x1290#64) 0x50
              (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch) pa sa (48 + m.freeStackNeed))
          · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
            apply frame_pure_pre rfl; sep_frame; exact Entails.rfl
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x1290#64, ch, pa, sa, rfl⟩
          · rfl
          · dsimp only [dropGlueFixedSpec]
            prog_steps 1
            exact apply_lhs (by sep_perm) (bupd_intro (ptsToUninit (ab 0 + 0x1290#64) 0x50))
              (Entails.trans (by sep_perm) hk197)
    · have hm := bupd_merge3 (a1 := ab 0 + 0x1260#64) (a2 := ab 0 + 0x1290#64) (a3 := ab 0 + 0x12e0#64)
        (n1 := 0x30) (n2 := 0x50) (n3 := 0xe0) (tot := 0x160)
        Entails.rfl Entails.rfl Entails.rfl
        (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
      exact apply_lhs (by sep_perm) hm (Entails.trans (by sep_perm) hk)
  dsimp only [PqRatchetStatePBOwn]
  elim_pure _
  cases hvn : st.versionNegotiation with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    elim_ex tailV; elim_pure ⟨_, htV⟩
    prog_steps 10
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · refine apply_lhs (by sep_perm)
        (optNiche_to_uninit (ab 0 + 0x1260#64) vecNoneNicheWord tailV 40 htV (by omega)) ?_
      exact h195 _ (by simp only [BitVec.add_assoc]; sep_perm)
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    elim_ex padV; elim_pure ⟨_, hpV⟩
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
    elim_ex capV; elim_ex ptrV; elim_pure hcV
    have hreclaim_vn : ((ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capV) ∗
        ptsToU64 (ab 0 + 0x1260#64 + 8#64) .full ptrV ∗
        ptsToU64 (ab 0 + 0x1260#64 + 16#64) .full (BitVec.ofNat 64 vn.authKey.length)) ∗
        SpqrSendDefs.OptChainParamsPBOwn (ab 0 + 0x1260#64 + 0x18#64) .full vn.chainParams ∗
        (ptsToU32 (ab 0 + 0x1260#64 + 0x24#64) .full vn.direction ∗
         ptsToU32 (ab 0 + 0x1260#64 + 0x28#64) .full vn.minVersion ∗
         ptsTo (ab 0 + 0x1260#64 + 0x2c#64) .full padV)) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x30 :=
      bupd_merge3
        (vecHdr_to_uninit (ab 0 + 0x1260#64) (BitVec.ofNat 64 capV) ptrV (BitVec.ofNat 64 vn.authKey.length))
        (optChainParams_to_uninit (ab 0 + 0x1260#64 + 0x18#64) vn.chainParams)
        (bupd_merge3 (ptsToU32_to_uninit _ _) (ptsToU32_to_uninit _ _)
          (ptsTo_full_to_uninit_len _ padV 4 hpV)
          (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) rfl)
        rfl (by simp only [BitVec.add_assoc]) (by decide)
    prog_steps 10
    refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
    · have hcz : capV = 0 := slt_one_of_lt63 hcV.2.2.1 hbr
      subst hcz; simp only [ite_true]
      refine apply_lhs (by simp only [BitVec.add_assoc]; sep_perm) hreclaim_vn ?_
      exact h195 _ (by sep_perm)
    · have hcnz : capV ≠ 0 := by intro h; subst h; simp [BitVec.slt_eq_decide] at hbr
      simp only [hcnz, ite_false]
      prog_steps 10
      apply call_void_bupd (xs := [ptrV, BitVec.ofNat 64 capV, 1#64])
        (Pre1 := (ptsTo ptrV .full vn.authKey ∗
          ptsToUninit (ptrV + BitVec.ofNat 64 vn.authKey.length) (capV - vn.authKey.length)) ∗
          m.Block ptrV capV ∗ m.Heap pa sa)
        (abi := freeBlockNoRefundSpec m.Heap m.Block ptrV capV pa sa m.freeStackNeed)
      · sep_frame; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono (byteVec_buf_to_uninit ptrV vn.authKey capV hcV.2.1 (by omega)) Entails.rfl)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, hcV.2.2.2.1⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ptrV, capV, pa, sa, rfl⟩
      · rfl
      · dsimp only [freeBlockNoRefundSpec]
        prog_steps 1
        refine apply_lhs (by simp only [BitVec.add_assoc]; sep_perm) hreclaim_vn ?_
        exact h195 _ (by sep_perm)

/-- `B187..B192`: packs `Result<Send, Error>::Ok` into `sretPtr`, drops key/optional buffer and
`PqRatchetStatePBOwn` (`B193`), joining `B100`. -/
theorem b187_store_send_and_drop_ok (dqJt : Dfrac) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (stateBs msgBs keyBs : List (BitVec 8)) (keyCap : Nat) (keyPtr : BitVec 64)
    (hkey : keyBs.length ≤ keyCap ∧ keyCap < 2 ^ 63 ∧ keyPtr ≠ 0#64 ∧ keyPtr.toNat + keyCap ≤ 2 ^ 64)
    (dropCap : Nat) (dropPtr dropFlag : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (st : PqRatchetState) (chainCap x23 : BitVec 64)
    (hchain : (chainCap + 1#64 == 0#64) = st.chain.isNone)
    (pa sa : Nat) (_hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : (SendResultOwn m.Block sretPtr .full
              (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
           (|==> (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
                  ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
                  ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗
                  ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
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
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 187, [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
  sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x590#64) stateBs]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun capS => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ptrS => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcS => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0xff0#64) .full msgBs ∗ _) ?_
  sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0xff0#64) msgBs]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun capM => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ptrM => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hcM => ?_
  let DeadPre : SepProp :=
    |==> (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
          ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
          ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)
  have h191 : ∀ (P0 : SepProp),
      (P0 ⊢ (SendResultOwn m.Block sretPtr .full
               (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
             DeadPre ∗
             (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
              then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
             PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full st ∗
             ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R)) →
      P0 ⊢ spqrWP 191, [.int .w64 dropFlag, .int .w64 (BitVec.ofNat 64 dropCap),
        .int .w64 x23, .int .w64 chainCap, .int .w64 dropPtr] := by
    intro P0 hP0; refine Entails.trans hP0 ?_
    have hk193 := b193_drop_pq_state_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt st chainCap x23 hchain pa sa
      (SendResultOwn m.Block sretPtr .full
          (.ok { state := stateBs, msg := msgBs, key := if keyBs.isEmpty then none else some keyBs }) ∗
       DeadPre ∗ R) ?_
    · prog_steps 10
      refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
      · have hskip := (dropCap_skip_iff dropCap dropFlag hdropCap).mp hbr
        simp only [hskip, ite_false]; exact Entails.trans (by sep_perm) hk193
      · have hdo : dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 :=
          Classical.byContradiction fun hc => by
            have h0 := (dropCap_skip_iff dropCap dropFlag hdropCap).mpr hc
            rw [h0] at hbr; cases hbr
        simp only [hdo.1, hdo.2.1, hdo.2.2, ne_eq, not_false_eq_true, and_self, ite_true]
        have hptr := hdrop hdo.1 hdo.2.1 hdo.2.2
        prog_steps 10
        apply call_void (xs := [dropPtr, BitVec.ofNat 64 dropCap, 1#64])
          (abi := freeBlockNoRefundSpec m.Heap m.Block dropPtr dropCap pa sa m.freeStackNeed)
        · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
          apply frame_pure_pre ⟨rfl, hptr⟩; sep_frame; exact Entails.rfl
        · dsimp only [cliSpqrSendEnvCtx]; exact ⟨dropPtr, dropCap, pa, sa, rfl⟩
        · rfl
        · dsimp only [freeBlockNoRefundSpec]; prog_steps 1; exact Entails.trans (by sep_perm) hk193
    · have hjoin : (DeadPre ∗ (|==> ptsToUninit (ab 0 + 0x1260#64) 0x160)) ⊢
          |==> (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
                ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
                ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗
                ptsToUninit (ab 0 + 0x1be0#64) 0x10) :=
        Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
      exact apply_lhs (by sep_perm) hjoin (Entails.trans (by sep_perm) hk)
  prog_alloca_split sretPtr into [16, 16, 16, 8, 16]
  prog_alloca_split (ab 0 + 0x1060#64) into [16, 8, 16, 8]
  rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by bv_omega,
      show ab 0 + 0x1060#64 + 24#64 = ab 0 + 0x1078#64 by bv_omega,
      show ab 0 + 0x1060#64 + 40#64 = ab 0 + 0x1088#64 by bv_omega]
  sep_rw [(ptsTo_v128_eq_u64_pair (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM).symm]
  sep_rw [(ptsTo_v128_eq_u64_pair (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS).symm]
  prog_steps 18
  sep_rw [ptsTo_v128_eq_u64_pair (ab 0 + 0x1078#64) (BitVec.ofNat 64 capM) ptrM]
  rw [show ab 0 + 0x1078#64 = ab 0 + 0x1070#64 + 8#64 by bv_omega,
      show ab 0 + 0x1070#64 + 8#64 + 8#64 = ab 0 + 0x1080#64 by bv_omega,
      show ab 0 + 0x1088#64 = ab 0 + 0x1080#64 + 8#64 by bv_omega]
  sep_rw [(ptsTo_v128_eq_u64_pair (ab 0 + 0x1070#64) (BitVec.ofNat 64 stateBs.length) (BitVec.ofNat 64 capM)).symm]
  sep_rw [(ptsTo_v128_eq_u64_pair (ab 0 + 0x1080#64) ptrM (BitVec.ofNat 64 msgBs.length)).symm]
  prog_steps 20
  sep_rw [ptsTo_v128_eq_u64_pair sretPtr (BitVec.ofNat 64 capS) ptrS]
  sep_rw [ptsTo_v128_eq_u64_pair (sretPtr + 0x10#64) (BitVec.ofNat 64 stateBs.length) (BitVec.ofNat 64 capM)]
  sep_rw [ptsTo_v128_eq_u64_pair (sretPtr + 0x20#64) ptrM (BitVec.ofNat 64 msgBs.length)]
  sep_rw [ptsTo_v128_eq_u64_pair (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS]
  sep_rw [ptsTo_v128_eq_u64_pair (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM]
  have hS := pack_spqrByteVecOwn m.Block sretPtr ptrS capS stateBs ⟨by omega, hcS.2⟩
  have hM : (ptsToU64 (sretPtr + 0x10#64 + 8#64) .full (BitVec.ofNat 64 capM) ∗
      ptsToU64 (sretPtr + 0x20#64) .full ptrM ∗
      ptsToU64 (sretPtr + 0x20#64 + 8#64) .full (BitVec.ofNat 64 msgBs.length) ∗
      (if capM = 0 then emp else ptsTo ptrM .full msgBs ∗
        ptsToUninit (ptrM + BitVec.ofNat 64 msgBs.length) (capM - msgBs.length) ∗ m.Block ptrM capM)) ⊢
      SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs := by
    have hm' := pack_spqrByteVecOwn m.Block (sretPtr + 24#64) ptrM capM msgBs ⟨by bv_omega, hcM.2⟩
    refine Entails.trans ?_ hm'
    rw [show sretPtr + 0x10#64 + 8#64 = sretPtr + 24#64 by bv_omega,
        show sretPtr + 0x20#64 = sretPtr + 24#64 + 8#64 by bv_omega,
        show sretPtr + 24#64 + 8#64 + 8#64 = sretPtr + 24#64 + 16#64 by bv_omega]
    exact Entails.rfl
  have hsend : ∀ okK, (SpqrByteVecOwn m.Block sretPtr .full stateBs ∗
      SpqrByteVecOwn m.Block (sretPtr + 24#64) .full msgBs ∗
      SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full okK) ⊢
      SendResultOwn m.Block sretPtr .full (.ok { state := stateBs, msg := msgBs, key := okK }) :=
    fun _ => pure_sepConj_intro_left hsret Entails.rfl
  have h1060_recl : (ptsTo (ab 0 + 0x1060#64) .full (Val.encodeLE .w128 (.v128 (ptrS ++ BitVec.ofNat 64 capS))) ∗
      ptsTo (ab 0 + 0x1070#64) .full (leBytes128 (BitVec.ofNat 64 capM ++ BitVec.ofNat 64 stateBs.length)) ∗
      ptsTo (ab 0 + 0x1080#64) .full (leBytes128 (BitVec.ofNat 64 msgBs.length ++ ptrM))) ⊢
      |==> ptsToUninit (ab 0 + 0x1060#64) 0x30 :=
    bupd_merge3
      (ptsTo_full_to_uninit_len _ _ 16 (by simp [Val.encodeLE, leBytes128]))
      (ptsTo_full_to_uninit_len _ _ 16 (by simp [leBytes128]))
      (ptsTo_full_to_uninit_len _ _ 16 (by simp [leBytes128]))
      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
  have h1be0_recl : ptsTo (ab 0 + 0x1be0#64) .full (Val.encodeLE .w128 (.v128 (ptrS ++ BitVec.ofNat 64 capS))) ⊢
      |==> ptsToUninit (ab 0 + 0x1be0#64) 0x10 :=
    ptsTo_full_to_uninit_len _ _ 16 (by simp [Val.encodeLE, leBytes128])
  have hdead_pack : ((|==> ptsToUninit (ab 0 + 0x08#64) 8) ∗
      (|==> ptsToUninit (ab 0 + 0x18#64) 24) ∗
      (|==> ptsToUninit (ab 0 + 0x590#64) 24) ∗
      (|==> ptsToUninit (ab 0 + 0xff0#64) 24) ∗
      (|==> ptsToUninit (ab 0 + 0x1060#64) 0x30) ∗
      (|==> ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ⊢ DeadPre := by
    dsimp only [DeadPre]
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) (bupd_sepConj _ _)
  refine wp_if_split (fun hkey0 => ?_) (fun hkey0 => ?_)
  · have hke : keyBs.isEmpty = true := by
      have : keyBs.length = 0 := cap_eq_zero_of_bv_eq (by omega) hkey0
      cases keyBs with | nil => rfl | cons _ _ => simp at this
    rw [hke] at h191; simp only [ite_true] at h191
    prog_steps 4
    refine elim_uninit_frame (a := sretPtr + 0x38#64) (n := 16) (by sep_perm) fun kTail hkTail => ?_
    prog_steps 8
    have hK : (ptsToU64 (sretPtr + 0x30#64) .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 0x38#64) .full kTail) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full none := by
      unfold SpqrOptByteVecOwn Protocol.DefsLayout.OptVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ kTail)
      refine pure_sepConj_intro_left ⟨by bv_omega, hkTail⟩ ?_
      simp only [vecNoneNicheWord, BitVec.add_assoc]; sep_perm
    refine wp_if_split (fun hkcz => ?_) (fun hkcz => ?_)
    · have hk0 : keyCap = 0 := cap_eq_zero_of_bv_eq hkey.2.1 hkcz
      subst hk0; simp only [ite_true]
      refine apply_lhs (by sep_perm) hS ?_
      refine apply_lhs (by sep_perm) hM ?_
      refine apply_lhs (by sep_perm) hK ?_
      refine apply_lhs (by sep_perm) (hsend none) ?_
      refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr) ?_
      refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag 0#64) ?_
      refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)) ?_
      refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)) ?_
      refine apply_lhs (by sep_perm) h1060_recl ?_
      refine apply_lhs (by sep_perm) h1be0_recl ?_
      refine apply_lhs (by sep_perm) hdead_pack ?_
      exact h191 _ (by sep_perm)
    · have hknz : keyCap ≠ 0 := by intro h; subst h; simp at hkcz
      simp only [hknz, ite_false]
      prog_steps 10
      apply call_void_bupd (xs := [keyPtr, BitVec.ofNat 64 keyCap, 1#64])
        (Pre1 := (ptsTo keyPtr .full keyBs ∗
          ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length)) ∗
          m.Block keyPtr keyCap ∗ m.Heap pa sa)
        (abi := freeBlockNoRefundSpec m.Heap m.Block keyPtr keyCap pa sa m.freeStackNeed)
      · sep_frame; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono (byteVec_buf_to_uninit keyPtr keyBs keyCap hkey.1 (by omega)) Entails.rfl)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, hkey.2.2.1⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨keyPtr, keyCap, pa, sa, rfl⟩
      · rfl
      · dsimp only [freeBlockNoRefundSpec]; prog_steps 1
        refine apply_lhs (by sep_perm) hS ?_
        refine apply_lhs (by sep_perm) hM ?_
        refine apply_lhs (by sep_perm) hK ?_
        refine apply_lhs (by sep_perm) (hsend none) ?_
        refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr) ?_
        refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag (BitVec.ofNat 64 keyCap)) ?_
        refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)) ?_
        refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)) ?_
        refine apply_lhs (by sep_perm) h1060_recl ?_
        refine apply_lhs (by sep_perm) h1be0_recl ?_
        refine apply_lhs (by sep_perm) hdead_pack ?_
        exact h191 _ (by sep_perm)
  · have hke : keyBs.isEmpty = false := by
      cases h : keyBs with | nil => rw [h] at hkey0; simp at hkey0 | cons _ _ => rfl
    rw [hke] at h191; simp only [Bool.false_eq_true, ite_false] at h191
    prog_alloca_split (sretPtr + 0x38#64) into [8, 8]
    prog_steps 14
    have hK : (ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 keyCap) ∗
        ptsToU64 (sretPtr + 0x38#64) .full keyPtr ∗
        ptsToU64 (sretPtr + 0x38#64 + 8#64) .full (BitVec.ofNat 64 keyBs.length) ∗
        (if keyCap = 0 then emp else ptsTo keyPtr .full keyBs ∗
          ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap)) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 48#64) .full (some keyBs) := by
      have hk' := pack_spqrByteVecOwn m.Block (sretPtr + 48#64) keyPtr keyCap keyBs ⟨by bv_omega, hkey⟩
      rw [show sretPtr + 48#64 = sretPtr + 0x30#64 by bv_omega,
          show sretPtr + 0x30#64 + 8#64 = sretPtr + 0x38#64 by bv_omega,
          show sretPtr + 0x30#64 + 16#64 = sretPtr + 0x38#64 + 8#64 by bv_omega] at hk'
      exact hk'
    refine apply_lhs (by sep_perm) hS ?_
    refine apply_lhs (by sep_perm) hM ?_
    refine apply_lhs (by sep_perm) hK ?_
    refine apply_lhs (by sep_perm) (hsend (some keyBs)) ?_
    refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x08#64) keyPtr) ?_
    refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x18#64) (BitVec.ofNat 64 keyBs.length) dropFlag (BitVec.ofNat 64 keyCap)) ?_
    refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 capS) ptrS (BitVec.ofNat 64 stateBs.length)) ?_
    refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0xff0#64) (BitVec.ofNat 64 capM) ptrM (BitVec.ofNat 64 msgBs.length)) ?_
    refine apply_lhs (by sep_perm) h1060_recl ?_
    refine apply_lhs (by sep_perm) h1be0_recl ?_
    refine apply_lhs (by sep_perm) hdead_pack ?_
    exact h191 _ (by sep_perm)

end StateDrop

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop
