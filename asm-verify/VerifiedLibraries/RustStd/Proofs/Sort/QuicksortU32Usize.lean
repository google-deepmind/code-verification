/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32UsizeHelpers
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32UsizeSmall
import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32UsizePart

/-!
# ProofLib V5 Verification of `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>`

Top-level Tier-1 `Mem2Reg` + `MidProg` self-recursive verification of Rust 1.98.1's
`quicksort<(u32, usize), PartialOrd::lt>` (`quicksortU32UsizeCanonAtom`, 480 instructions,
`frameSize = 880`), assembling:
- `QuicksortU32UsizeSmall.smallsort_ok` (`len ≤ 32`),
- `QuicksortU32UsizePart.{choose_pivot_inline_buf_ok, partition_lt_buf_ok, partition_le_buf_ok}`,
- the `heapsort` tail-call (`sym = 3, cc = 3`) and `median3_rec` call (`sym = 1, cc = 2`),
- the main tail-loop and depth induction over `limit`,
- the L1/L2 atom-bridge lowering cert (`quicksortU32Usize_lowerSoundWith`), and
- placement-generic retagging (`ruststd_quicksort_u32_usize_fnSpecAt`,
  `ruststd_quicksort_u32_usize_abi_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.V4.Tactics
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp
open VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

local instance : DecidableRel u32UsizeLt := decU32UsizeLt
local instance : DecidableRel u32UsizeLe := decU32UsizeLe

/-! ## 1. Main Quicksort Tail-Loop (`blk 7, 8, 9, 18..21, 29, 42, 47, 99`) -/

private theorem qs_loop_ok {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    (ab : AllocaId → BitVec 64) (maxLen : Nat)
    (hHeap : ∀ p n b,
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 3 3
        { cc := 3
          pre := fun a => ⌜a = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n)] ∧ b.length = 16 * n ∧ 16 * n < 2 ^ 64⌝ ∗ ptsTo p .full b
          post := fun _ rs => ∃ₛ b' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ b'.length = 16 * n ∧ List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗ ptsTo p .full b' })
    (hMed : ∀ b bs' sl lo hi ia ib ic n, n ≤ maxLen / 8 →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 1 2
        { cc := 2
          pre := fun a => ⌜a = [.int .w64 (b + BitVec.ofNat 64 (16 * ia)), .int .w64 (b + BitVec.ofNat 64 (16 * ib)), .int .w64 (b + BitVec.ofNat 64 (16 * ic)), .int .w64 (BitVec.ofNat 64 n)] ∧
            bs'.length = 16 * sl ∧ 16 * sl < 2 ^ 64 ∧ n < 2 ^ 64 ∧ lo ≤ ia ∧ lo ≤ ib ∧ lo ≤ ic ∧ ia < hi ∧ ib < hi ∧ ic < hi ∧ hi ≤ sl ∧ ia + n ≤ hi ∧ ib + n ≤ hi ∧ ic + n ≤ hi⌝ ∗ ptsTo b .full bs'
          post := fun _ rs => (∃ₛ idx : Nat, ⌜lo ≤ idx ∧ idx < hi ∧ rs = [.int .w64 (b + BitVec.ofNat 64 (16 * idx))]⌝) ∗ ptsTo b .full bs' })
    (hSort4 : ∀ src dst bsSrc, bsSrc.length = 64 →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 4 3
        { cc := 3
          pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 64
          post := fun _ rs => ptsTo src .full bsSrc ∗ ∃ₛ bsDst : List (BitVec 8),
            ⌜(∃ r, rs = [r]) ∧ bsDst.length = 64 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst })
    (hSort8 : ∀ src dst scr bsSrc, bsSrc.length = 128 →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 0 1
        { cc := 1
          pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst, .int .w64 scr]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 128 ∗ ptsToUninit scr 128
          post := fun _ rs => ptsTo src .full bsSrc ∗ (∃ₛ bsDst : List (BitVec 8),
            ⌜(∃ r, rs = [r]) ∧ bsDst.length = 128 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst) ∗ ptsToUninit scr 128 })
    (hRec : ∀ p n a lim il b, lim < d → n ≤ maxLen →
      (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 2 0
        { cc := 0
          pre := fun args => ⌜args = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n), .int .w64 (ancPtrUsize a), .int .w64 (BitVec.ofNat 64 lim), .int .w64 il] ∧
            b.length = 16 * n ∧ 16 * n < 2 ^ 64 ∧ lim < 2 ^ 32 ∧ ancValidUsize a b⌝ ∗ ptsTo p .full b ∗ ancOwnUsize a
          post := fun _ rs => (∃ₛ b' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ b'.length = 16 * n ∧ List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗ ptsTo p .full b') ∗ ancOwnUsize a }) :
    ∀ (len : Nat) (ptr : BitVec 64) (anc : PairAncPivot) (limit : Nat) (isLess : BitVec 64)
      (bs : List (BitVec 8)) (F : SepProp) (post tailPost : List Val → SepProp),
      len ≤ maxLen → limit ≤ d → limit < 2 ^ 32 → bs.length = 16 * len → 16 * len < 2 ^ 64 → ancValidUsize anc bs →
      (∀ (rv : Val) (bs' : List (BitVec 8)), bs'.length = 16 * len →
        List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) →
        List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs') →
        ptsTo ptr .full bs' ∗ ancOwnUsize anc ∗ F ⊢ post [rv]) →
      (∀ (rv : Val) (bs' : List (BitVec 8)), bs'.length = 16 * len →
        List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bs) →
        List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs') →
        ptsTo ptr .full bs' ∗ ancOwnUsize anc ∗ F ⊢ tailPost [rv]) →
      (∀ v0 v1 : Val,
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
            ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
            7 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
               .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] []) ∧
      (33 ≤ len →
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          if ((BitVec.ofNat 64 limit).truncate 32 == 0#32) = true then
            wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              47 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len)] []
          else
            wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              9 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
                 .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] []) ∧
      (∀ v0 v1 : Val,
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          if (BitVec.ofNat 64 len).ult 33#64 = true then
            wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              1 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len)] []
          else
            wpPromotedBlock (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
              ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
                 .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] []) := by
  let A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d
  haveI : BufRawSound BufRawSem.empty A { tlsBase := 0#64 } := instBufRawSoundEmptyProgArchN
  haveI : V4ArchSysFrame A := instV4ArchSysFrameProgArchN arm64V4Arch P ext { tlsBase := 0#64 } (fun o _ => onExit o) d
  have hKeptEq : planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab =
      (ptsToUninit (ab 0 + BitVec.ofNat 64 0) 784 ∗ emp) ∗ emp := rfl
  have hsplitAb16 : ptsToUninit (ab 0) 784 = ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 :=
    AtomSep.ptsToUninit_split (ab 0) 16 768 (by omega)
  have hKeptBack : ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 768 ⊢
      planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab := by
    rw [← hsplitAb16, hKeptEq, show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp]; sep_frame
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro ptr anc limit isLess bs F post tailPost hlenMax hlim_d hlim32 hbs hlen64 hanc hPost hTail
    have hblk8_body : 33 ≤ len →
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          if ((BitVec.ofNat 64 limit).truncate 32 == 0#32) = true then
            wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              47 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len)] []
          else
            wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              9 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
                 .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := by
      intro hge33
      have htr_lim : (BitVec.ofNat 64 limit).truncate 32 = BitVec.ofNat 32 limit := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hlim32]
      rw [htr_lim]
      by_cases hlim0 : limit = 0
      · subst hlim0
        funcm_branch
        · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          refine Entails.trans (by
            refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
              ptsTo ptr .full bs ∗ (ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
              (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hbs, hlen64⟩ (.refl _)) (.refl _)))
            (wpFuncM_tailCall_intro (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
            _ (hHeap ptr len bs) fun rs => ?_)
          change _ ∗ (∃ₛ _, _) ⊢ _
          rw [sepExists_sepConj_right]; refine sepExists_elim fun bs' => ?_
          rw [sepConj_comm, sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨⟨r0, hrs⟩, h1, h2, h3⟩ => ?_; subst hrs
          refine Entails.trans (by sep_perm : ptsTo ptr .full bs' ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
            ab16Own ab ∗ (ptsToUninit (ab 0 + 16#64) 768 ∗ (ptsTo ptr .full bs' ∗ ancOwnUsize anc ∗ F)))
            (Entails.trans (sepConj_mono (ab16Own_reclaim ab) (.refl _))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          exact Entails.trans (by sep_perm) (sepConj_mono hKeptBack (hTail r0 bs' h1 h2 h3))
        · exfalso; simp at *
      · have hlim_pos : 0 < limit := by omega
        have hne0 : (BitVec.ofNat 32 limit == 0#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim32] at this; omega
        rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (sepConj_mono (ptsTo_extract_va (by intro h; simp [h] at hbs; omega)) (.refl _)) ?_
        refine Entails.trans (by sep_perm : (⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo ptr .full bs) ∗
            ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
            ⌜ptr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗
            (ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
          (pure_sepConj_elim_left fun hvaPtr => ?_)
        have h19_body : ∀ (pivIdx : Nat) (vx1 : Val), pivIdx < len →
            ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
              if (ancPtrUsize anc == 0#64) = true then
                wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                  30 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 limit) - 1#32)),
                      .int .w64 (ancPtrUsize anc), .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
                      .int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx) - ptr), .int .w64 (ptr + BitVec.ofNat 64 len <<< 4)] []
              else
                wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                  20 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1, .int .w64 ptr,
                      .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 limit) - 1#32)),
                      .int .w64 (ancPtrUsize anc), .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
                      .int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx) - ptr), .int .w64 (ptr + BitVec.ofNat 64 len <<< 4)] [] := by
          intro pivIdx vx1 hpiv
          let pivVal := decodeU32UsizeAt bs pivIdx
          have hlim_sub : ((BitVec.ofNat 64 limit).truncate 32 - 1#32).zeroExtend 64 = BitVec.ofNat 64 (limit - 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth]
            simp [Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64), Nat.mod_eq_of_lt hlim32, Nat.mod_eq_of_lt (by omega : limit - 1 < 2 ^ 64)]
            omega
          have hsub_piv : ptr + BitVec.ofNat 64 (16 * pivIdx) - ptr = BitVec.ofNat 64 (16 * pivIdx) := by bv_solve
          have h30 :
              ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                  30 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                      .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ancPtrUsize anc),
                      .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
                      .int .w64 (BitVec.ofNat 64 (16 * pivIdx)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] [] := by
            have hcont42 : ∀ (leftOut : Nat) (bsOut scrOut : List (BitVec 8)),
                leftOut < len → bsOut.length = 16 * len → scrOut.length = 16 →
                decodeU32UsizeAt bsOut 0 = pivVal →
                List.Perm (decodeU32UsizeSlice bsOut) (decodeU32UsizeSlice bs) →
                (∀ k, 1 ≤ k → k < 1 + leftOut → u32UsizeLt (decodeU32UsizeAt bsOut k) pivVal) →
                (∀ k, 1 + leftOut ≤ k → k < len → u32UsizeLe pivVal (decodeU32UsizeAt bsOut k)) →
                (ptsTo ptr .full bsOut ∗ ptsTo (ab 0) .full scrOut ∗ emp) ∗ (ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                  wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                    42 [.int .w64 (BitVec.ofNat 64 leftOut), .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
                        .int .w64 isLess, .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ancPtrUsize anc),
                        .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := by
              intro leftOut bsOut scrOut hlo hbsOut hscrOut hpivOut hpermOut hltOut hgeOut
              funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
              refine Entails.trans (by sep_perm : (ptsTo ptr .full bsOut ∗ ptsTo (ab 0) .full scrOut ∗ emp) ∗ (ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                ptsTo ptr .full bsOut ∗ (ptsTo (ab 0) .full scrOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F)) ?_
              refine wpFuncM_load_slice_w128 rfl 0 (by omega) (by simp) ?_
              funcm_steps; rw [bv64_shl4]
              refine Entails.trans (by sep_perm : ptsTo ptr .full bsOut ∗ (ptsTo (ab 0) .full scrOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                ptsTo (ab 0) .full scrOut ∗ (ptsTo ptr .full bsOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (wpFuncM_store_slice_w128 rfl 0 (by omega) (by omega) (by simp) ?_)
              let scr1 := writeSlice scrOut 0 (Arm64.leBytes128 (Arm64.word128OfBytesLE bsOut 0))
              refine Entails.trans (by sep_perm : ptsTo (ab 0) .full scr1 ∗ (ptsTo ptr .full bsOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                ptsTo ptr .full bsOut ∗ (ptsTo (ab 0) .full scr1 ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (wpFuncM_load_slice_w128 rfl (16 * leftOut) (by omega) rfl ?_)
              funcm_steps
              refine Entails.trans (by sep_perm : ptsTo ptr .full bsOut ∗ (ptsTo (ab 0) .full scr1 ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                ptsTo (ab 0) .full scr1 ∗ (ptsTo ptr .full bsOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (wpFuncM_load_slice_w128 rfl 0 (by dsimp only [scr1]; rw [QuicksortU32Usize.writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega) (by simp) ?_)
              funcm_steps
              refine Entails.trans (by sep_perm : ptsTo (ab 0) .full scr1 ∗ (ptsTo ptr .full bsOut ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                ptsTo ptr .full bsOut ∗ (ptsTo (ab 0) .full scr1 ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (wpFuncM_store_slice_w128 rfl 0 (by omega) (by omega) (by simp) ?_)
              refine wpFuncM_store_slice_w128 rfl (16 * leftOut) (by rw [QuicksortU32Usize.writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega) (by rw [QuicksortU32Usize.writeSlice_length (by simp [Arm64.leBytes128]; omega)]; omega) rfl ?_
              have hscr1_eq : scr1 = readSlice bsOut 0 16 := by
                dsimp only [scr1]
                rw [leBytes128_word128OfBytesLE_eq_readSlice (by omega)]
                dsimp only [writeSlice]; simp [hscrOut, readSlice_length (by omega : 0 + 16 ≤ bsOut.length)]
              rw [hscr1_eq, leBytes128_word128OfBytesLE_eq_readSlice (by omega),
                  leBytes128_word128OfBytesLE_eq_readSlice (by rw [readSlice_length (by omega)]; omega),
                  show readSlice (readSlice bsOut 0 16) 0 16 = readSlice bsOut 0 16 by
                    rw [readSlice, List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)]; exact Nat.le_refl _)]]
              let bsSw := writeSlice (writeSlice bsOut 0 (readSlice bsOut (16 * leftOut) 16)) (16 * leftOut) (readSlice bsOut 0 16)
              have hsw := swap0_partition_props (P := fun x => u32UsizeLt x pivVal) (Q := fun x => u32UsizeLe pivVal x)
                hbsOut hlo hltOut hgeOut
              rcases hsw with ⟨hbsSw', hpSw, hpivSw, hLSw, hRSw⟩
              have hbsSw : bsSw.length = 16 * len := hbsSw'
              let bsL := bsSw.take (16 * leftOut)
              let bsP := readSlice bsSw (16 * leftOut) 16
              let bsR := bsSw.drop (16 * (leftOut + 1))
              have hbsL : bsL.length = 16 * leftOut := by simp [bsL, hbsSw]; omega
              have hbsP : bsP.length = 16 := readSlice_length (by omega)
              have hbsR : bsR.length = 16 * (len - (leftOut + 1)) := by simp [bsR, hbsSw]; omega
              have hsp3 := split3_ptsTo (ptr := ptr) hbsSw hlo hlen64
              have hancL : ancValidUsize anc bsL := ancValid_of_sub hanc fun x hx => by
                have hx1 : x ∈ decodeU32UsizeSlice bsSw := by
                  have htake := decodeU32UsizeSlice_take (bs := bsSw) (k := leftOut) (by omega)
                  rw [htake] at hx; exact List.mem_of_mem_take hx
                exact (hpSw.trans hpermOut).subset hx1
              have htr_lim1 : ((BitVec.ofNat 64 (limit - 1)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (limit - 1) := by
                apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : limit - 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : limit - 1 < 2 ^ 64)]
              rw [htr_lim1, hsp3]
              refine Entails.trans (by
                refine Entails.trans (by sep_perm : (ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR) ∗
                    (ptsTo (ab 0) .full (readSlice bsOut 0 16) ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                    (ptsTo ptr .full bsL ∗ ancOwnUsize anc) ∗ (ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR ∗ ptsTo (ab 0) .full (readSlice bsOut 0 16) ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                  (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hbsL, by omega, by omega, hancL⟩ (.refl _)) (.refl _)))
                (wpFuncM_call_intro (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
                _ (hRec ptr leftOut anc (limit - 1) isLess bsL (by omega) (by omega)) fun rs => ?_)
              change _ ∗ ((∃ₛ _, _) ∗ _) ⊢ _
              rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun bsL' => ?_
              have hpullL : ∀ {X Y Z : SepProp} {p : Prop}, X ∗ ((⌜p⌝ ∗ Y) ∗ Z) ⊢ ⌜p⌝ ∗ (X ∗ Y ∗ Z) :=
                fun {_ _ _ _} => by sep_perm
              refine Entails.trans hpullL (pure_sepConj_elim_left fun ⟨⟨r0, hrs⟩, hbsL', hpL', hpwL'⟩ => ?_); subst hrs
              have htoAb : ptsTo (ab 0) .full (readSlice bsOut 0 16) ⊢ ab16Own ab :=
                ab16Own_of_ptsTo ab _ (readSlice_length (by omega))
              funcm_steps
              refine wpFuncM_undef_intro fun vb _ => ?_
              funcm_steps
              have hpR_addr : ptr + BitVec.ofNat 64 (16 * leftOut) + 16#64 = ptr + BitVec.ofNat 64 (16 * (leftOut + 1)) := by
                rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_add]; congr 2
              rw [hpR_addr, bv64_add_not_eq_sub hlo (by omega)]
              have hP_dec : decodeU32UsizeAt bsP 0 = pivVal := by
                rw [decodeU32UsizeAt_readSlice (by omega)]; exact hpivSw.trans hpivOut
              have hR_ge : ∀ x ∈ decodeU32UsizeSlice bsR, u32UsizeLe pivVal x := fun x hx => by
                rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
                rw [decodeU32UsizeSlice_length hbsR] at hi
                rw [decodeU32UsizeSlice_getElem hbsR hi]
                have hd : decodeU32UsizeAt bsR i = decodeU32UsizeAt bsSw (leftOut + 1 + i) := by
                  have h1 := decodeU32UsizeSlice_drop (bs := bsSw) (k := leftOut + 1) (by omega)
                  have h2 : (decodeU32UsizeSlice bsR)[i]'(by rw [decodeU32UsizeSlice_length hbsR]; omega) =
                      ((decodeU32UsizeSlice bsSw).drop (leftOut + 1))[i]'(by rw [List.length_drop, decodeU32UsizeSlice_length hbsSw]; omega) := by
                    simp [bsR, h1]
                  rw [decodeU32UsizeSlice_getElem hbsR hi, List.getElem_drop, decodeU32UsizeSlice_getElem hbsSw (by omega)] at h2
                  exact h2
                rw [hd]; exact hRSw (leftOut + 1 + i) (by omega) (by omega)
              have hL_le : ∀ x ∈ decodeU32UsizeSlice bsL', u32UsizeLe x pivVal := fun x hx => by
                have hx' := hpL'.subset hx
                rw [List.mem_iff_getElem] at hx'; rcases hx' with ⟨i, hi, rfl⟩
                rw [decodeU32UsizeSlice_length hbsL] at hi
                rw [decodeU32UsizeSlice_getElem hbsL hi]
                have hd : decodeU32UsizeAt bsL i = decodeU32UsizeAt bsSw i := by
                  have h1 := decodeU32UsizeSlice_take (bs := bsSw) (k := leftOut) (by omega)
                  have h2 : (decodeU32UsizeSlice bsL)[i]'(by rw [decodeU32UsizeSlice_length hbsL]; omega) =
                      ((decodeU32UsizeSlice bsSw).take leftOut)[i]'(by rw [List.length_take, decodeU32UsizeSlice_length hbsSw]; omega) := by
                    simp [bsL, h1]
                  rw [decodeU32UsizeSlice_getElem hbsL hi, List.getElem_take, decodeU32UsizeSlice_getElem hbsSw (by omega)] at h2
                  exact h2
                rw [hd]; exact u32UsizeLe_of_lt (hLSw i hi)
              have hcomb : ∀ bsR' : List (BitVec 8), bsR'.length = 16 * (len - (leftOut + 1)) →
                  List.Perm (decodeU32UsizeSlice bsR') (decodeU32UsizeSlice bsR) →
                  List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsR') →
                  let bsAll := bsL' ++ bsP ++ bsR'
                  bsAll.length = 16 * len ∧
                  List.Perm (decodeU32UsizeSlice bsAll) (decodeU32UsizeSlice bs) ∧
                  List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsAll) ∧
                  (ptsTo ptr .full bsL' ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗
                   ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR' ⊢ ptsTo ptr .full bsAll) := by
                intro bsR' hbsR' hpR' hpwR' bsAll
                have hsplit3_eq : bsL ++ bsP ++ bsR = bsSw := by
                  simp only [bsL, bsP, bsR, readSlice, List.append_assoc]
                  rw [show 16 * (leftOut + 1) = 16 * leftOut + 16 by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
                have hperm3 := perm_bs_of_split3 hbsL hbsP hbsL' hbsR' hpL' hpR'
                have hpwAll : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsAll) := by
                  dsimp only [bsAll]
                  rw [decodeU32UsizeSlice_append (a := bsL' ++ bsP) (by simp [hbsL', hbsP]),
                      decodeU32UsizeSlice_append (a := bsL') (by rw [hbsL']; omega),
                      show decodeU32UsizeSlice bsP = [pivVal] by
                        have hbsP1 : bsP.length = 16 * 1 := by omega
                        refine List.ext_getElem (by simp [decodeU32UsizeSlice_length hbsP1]) fun i hi _ => ?_
                        have hi0 : i = 0 := by simp [decodeU32UsizeSlice_length hbsP1] at hi; omega
                        subst hi0; simpa [decodeU32UsizeSlice_getElem hbsP1] using hP_dec]
                  exact sorted_concat3 hpwL' hpwR' hL_le (fun y hy => hR_ge y (hpR'.subset hy))
                have hre3 : ptsTo ptr .full bsL' ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗
                    ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR' ⊢ ptsTo ptr .full bsAll := by
                  dsimp only [bsAll]
                  rw [ptsTo_append (bs1 := bsL' ++ bsP) (by simp [hbsL', hbsP, hbsR']; omega),
                      ptsTo_append (bs1 := bsL') (by simp [hbsL', hbsP]; omega),
                      hbsL', List.length_append, hbsL', hbsP, show 16 * leftOut + 16 = 16 * (leftOut + 1) by omega]
                  sep_perm
                exact ⟨by simp [bsAll, hbsL', hbsP, hbsR']; omega, hperm3.2.trans (hsplit3_eq ▸ hpSw.trans hpermOut), hpwAll, hre3⟩
              refine Entails.trans (by sep_perm : _ ⊢
                ptsTo (ab 0) .full (readSlice bsOut 0 16) ∗ (ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR ∗ ptsTo ptr .full bsL' ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (Entails.trans (sepConj_mono htoAb (.refl _)) ?_)
              by_cases hpivPtr0 : ptr + BitVec.ofNat 64 (16 * leftOut) = 0#64
              · have hnext := (ih (len - (leftOut + 1)) (by omega) (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) none (limit - 1) isLess bsR
                  (ptsTo ptr .full bsL' ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ancOwnUsize anc ∗ F) post tailPost
                  (by omega) (by omega) (by omega) hbsR (by omega) trivial
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hPost rv _ ha hb hc)))
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hTail rv _ ha hb hc)))).2.2 r0 vb
                rw [hpivPtr0] at hnext ⊢
                exact Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) hnext
              · have hnext := (ih (len - (leftOut + 1)) (by omega) (ptr + BitVec.ofNat 64 (16 * (leftOut + 1)))
                  (some (ptr + BitVec.ofNat 64 (16 * leftOut), .full, bsP)) (limit - 1) isLess bsR
                  (ptsTo ptr .full bsL' ∗ ancOwnUsize anc ∗ F) post tailPost
                  (by omega) (by omega) (by omega) hbsR (by omega) ⟨hpivPtr0, hbsP, fun x hx => by rw [hP_dec]; exact hR_ge x hx⟩
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hPost rv _ ha hb hc)))
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hTail rv _ ha hb hc)))).2.2 r0 vb
                exact Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) hnext
            refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
              ab16Own ab ∗ (ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F)) ?_
            rw [ab16Own, sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
            · have hreach := partition_lt_buf_ok ext.symAddr ab ptr len pivIdx (.int .w64 isLess) (.int .w64 (BitVec.ofNat 64 (limit - 1))) (.int .w64 (ancPtrUsize anc)) bs (.uninit (ab 0) 16) (Or.inl rfl) hge33 hpiv hbs (hbs ▸ hvaPtr)
              have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                (ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hreach
                (fun nb nvs nrs m' ⟨leftOut, bsOut, scrOut, hlo, hbsOut, hscrOut, hpivOut, hpermOut, hltOut, hgeOut, hJ, hm'⟩ => by
                  cases hJ; subst hm'; exact hcont42 leftOut bsOut scrOut hlo hbsOut hscrOut hpivOut hpermOut hltOut hgeOut)
                (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hJ, _⟩; cases hJ)
              exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ _; sep_perm) hwp
            · rw [sepExists_sepConj_left]; refine sepExists_elim fun scr => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hscr16 => ?_
              have hreach := partition_lt_buf_ok ext.symAddr ab ptr len pivIdx (.int .w64 isLess) (.int .w64 (BitVec.ofNat 64 (limit - 1))) (.int .w64 (ancPtrUsize anc)) bs (.init (ab 0) .full scr) (Or.inr ⟨scr, hscr16, rfl⟩) hge33 hpiv hbs (hbs ▸ hvaPtr)
              have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                (ancOwnUsize anc ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hreach
                (fun nb nvs nrs m' ⟨leftOut, bsOut, scrOut, hlo, hbsOut, hscrOut, hpivOut, hpermOut, hltOut, hgeOut, hJ, hm'⟩ => by
                  cases hJ; subst hm'; exact hcont42 leftOut bsOut scrOut hlo hbsOut hscrOut hpivOut hpermOut hltOut hgeOut)
                (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hJ, _⟩; cases hJ)
              exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full scr ∗ emp) ∗ _; sep_perm) hwp
          rw [bv64_shl4, hlim_sub, hsub_piv]
          cases anc with
          | none =>
            simp only [ancPtrUsize, beq_self_eq_true, ↓reduceIte]
            exact h30
          | some ap =>
            rcases ap with ⟨ancPtr, ancDq, ancBs⟩
            rcases hanc with ⟨hancNe, hanc16, hancLe⟩
            have hancNeB : (ancPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hancNe
            simp only [ancPtrUsize, hancNeB, Bool.false_eq_true, ↓reduceIte]
            let ancVal := decodeU32UsizeAt ancBs 0
            have h22 : u32UsizeLe pivVal ancVal →
                ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                  wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                    22 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1,
                        .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                        .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ab 0), .int .w64 (ab 0 + 8#64),
                        .int .w64 112#64, .int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)),
                        .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] [] := by
              intro hpiv_le_anc
              have hcont22 : ∀ (leftOut : Nat) (bsSw scrOut : List (BitVec 8)),
                  leftOut < len → bsSw.length = 16 * len → scrOut.length = 16 →
                  decodeU32UsizeAt bsSw leftOut = pivVal →
                  List.Perm (decodeU32UsizeSlice bsSw) (decodeU32UsizeSlice bs) →
                  (∀ k, k < leftOut → u32UsizeLe (decodeU32UsizeAt bsSw k) pivVal) →
                  (∀ k, leftOut + 1 ≤ k → k < len → u32UsizeLt pivVal (decodeU32UsizeAt bsSw k)) →
                  (ptsTo ptr .full bsSw ∗ ptsTo (ab 0) .full scrOut ∗ emp) ∗ (ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                    wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                      7 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1,
                         .int .w64 (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))),
                         .int .w64 (BitVec.ofNat 64 (len - (leftOut + 1))), .int .w64 isLess,
                         .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 0#64,
                         .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := by
                intro leftOut bsSw scrOut hlo hbsSw hscrOut hpivSw hpermSw hLSw hRSw
                have htoAb : ptsTo (ab 0) .full scrOut ⊢ ab16Own ab := ab16Own_of_ptsTo ab scrOut hscrOut
                let bsL := bsSw.take (16 * leftOut)
                let bsP := readSlice bsSw (16 * leftOut) 16
                let bsR := bsSw.drop (16 * (leftOut + 1))
                have hbsL : bsL.length = 16 * leftOut := by simp [bsL, hbsSw]; omega
                have hbsP : bsP.length = 16 := readSlice_length (by omega)
                have hbsR : bsR.length = 16 * (len - (leftOut + 1)) := by simp [bsR, hbsSw]; omega
                have hpwL : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsL) := by
                  rw [List.pairwise_iff_getElem]; intro i j hi hj _
                  rw [decodeU32UsizeSlice_length hbsL] at hi hj
                  rw [decodeU32UsizeSlice_getElem hbsL hi, decodeU32UsizeSlice_getElem hbsL hj]
                  have hd : ∀ k < leftOut, decodeU32UsizeAt bsL k = decodeU32UsizeAt bsSw k := fun k hk => by
                    have h1 := decodeU32UsizeSlice_take (bs := bsSw) (k := leftOut) (by omega)
                    have h2 : (decodeU32UsizeSlice bsL)[k]'(by rw [decodeU32UsizeSlice_length hbsL]; omega) =
                        ((decodeU32UsizeSlice bsSw).take leftOut)[k]'(by rw [List.length_take, decodeU32UsizeSlice_length hbsSw]; omega) := by simp [bsL, h1]
                    rw [decodeU32UsizeSlice_getElem hbsL hk, List.getElem_take, decodeU32UsizeSlice_getElem hbsSw (by omega)] at h2; exact h2
                  rw [hd i hi, hd j hj]
                  have hmem_j : decodeU32UsizeAt bsSw j ∈ decodeU32UsizeSlice bs := by
                    apply hpermSw.subset; rw [List.mem_iff_getElem]
                    exact ⟨j, by rw [decodeU32UsizeSlice_length hbsSw]; omega, decodeU32UsizeSlice_getElem hbsSw (by omega)⟩
                  exact u32UsizeLe_trans (hLSw i hi) (u32UsizeLe_trans hpiv_le_anc (hancLe _ hmem_j))
                have hP_dec : decodeU32UsizeAt bsP 0 = pivVal := by rw [decodeU32UsizeAt_readSlice (by omega)]; exact hpivSw
                have hL_le : ∀ x ∈ decodeU32UsizeSlice bsL, u32UsizeLe x pivVal := fun x hx => by
                  rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
                  rw [decodeU32UsizeSlice_length hbsL] at hi; rw [decodeU32UsizeSlice_getElem hbsL hi]
                  have hd : decodeU32UsizeAt bsL i = decodeU32UsizeAt bsSw i := by
                    have h1 := decodeU32UsizeSlice_take (bs := bsSw) (k := leftOut) (by omega)
                    have h2 : (decodeU32UsizeSlice bsL)[i]'(by rw [decodeU32UsizeSlice_length hbsL]; omega) =
                        ((decodeU32UsizeSlice bsSw).take leftOut)[i]'(by rw [List.length_take, decodeU32UsizeSlice_length hbsSw]; omega) := by simp [bsL, h1]
                    rw [decodeU32UsizeSlice_getElem hbsL hi, List.getElem_take, decodeU32UsizeSlice_getElem hbsSw (by omega)] at h2; exact h2
                  rw [hd]; exact hLSw i hi
                have hR_ge : ∀ x ∈ decodeU32UsizeSlice bsR, u32UsizeLe pivVal x := fun x hx => by
                  rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
                  rw [decodeU32UsizeSlice_length hbsR] at hi; rw [decodeU32UsizeSlice_getElem hbsR hi]
                  have hd : decodeU32UsizeAt bsR i = decodeU32UsizeAt bsSw (leftOut + 1 + i) := by
                    have h1 := decodeU32UsizeSlice_drop (bs := bsSw) (k := leftOut + 1) (by omega)
                    have h2 : (decodeU32UsizeSlice bsR)[i]'(by rw [decodeU32UsizeSlice_length hbsR]; omega) =
                        ((decodeU32UsizeSlice bsSw).drop (leftOut + 1))[i]'(by rw [List.length_drop, decodeU32UsizeSlice_length hbsSw]; omega) := by simp [bsR, h1]
                    rw [decodeU32UsizeSlice_getElem hbsR hi, List.getElem_drop, decodeU32UsizeSlice_getElem hbsSw (by omega)] at h2; exact h2
                  rw [hd]; exact u32UsizeLe_of_lt (hRSw (leftOut + 1 + i) (by omega) (by omega))
                have hcomb : ∀ bsR' : List (BitVec 8), bsR'.length = 16 * (len - (leftOut + 1)) →
                    List.Perm (decodeU32UsizeSlice bsR') (decodeU32UsizeSlice bsR) →
                    List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsR') →
                    let bsAll := bsL ++ bsP ++ bsR'
                    bsAll.length = 16 * len ∧
                    List.Perm (decodeU32UsizeSlice bsAll) (decodeU32UsizeSlice bs) ∧
                    List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsAll) ∧
                    (ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗
                     ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR' ⊢ ptsTo ptr .full bsAll) := by
                  intro bsR' hbsR' hpR' hpwR' bsAll
                  have hsplit3_eq : bsL ++ bsP ++ bsR = bsSw := by
                    simp only [bsL, bsP, bsR, readSlice, List.append_assoc]
                    rw [show 16 * (leftOut + 1) = 16 * leftOut + 16 by omega, ← List.drop_drop,
                        List.take_append_drop, List.take_append_drop]
                  have hperm3 := perm_bs_of_split3 hbsL hbsP hbsL hbsR' (List.Perm.refl _) hpR'
                  have hpwAll : List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsAll) := by
                    dsimp only [bsAll]
                    rw [decodeU32UsizeSlice_append (a := bsL ++ bsP) (by simp [hbsL, hbsP]),
                        decodeU32UsizeSlice_append (a := bsL) (by rw [hbsL]; omega),
                        show decodeU32UsizeSlice bsP = [pivVal] by
                          have hbsP1 : bsP.length = 16 * 1 := by omega
                          refine List.ext_getElem (by simp [decodeU32UsizeSlice_length hbsP1]) fun i hi _ => ?_
                          have hi0 : i = 0 := by simp [decodeU32UsizeSlice_length hbsP1] at hi; omega
                          subst hi0; simpa [decodeU32UsizeSlice_getElem hbsP1] using hP_dec]
                    exact sorted_concat3 hpwL hpwR' hL_le (fun y hy => hR_ge y (hpR'.subset hy))
                  have hre3 : ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗
                      ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR' ⊢ ptsTo ptr .full bsAll := by
                    dsimp only [bsAll]
                    rw [ptsTo_append (bs1 := bsL ++ bsP) (by simp [hbsL, hbsP, hbsR']; omega),
                        ptsTo_append (bs1 := bsL) (by simp [hbsL, hbsP]; omega),
                        hbsL, List.length_append, hbsL, hbsP, show 16 * leftOut + 16 = 16 * (leftOut + 1) by omega]
                    sep_perm
                  exact ⟨by have := hperm3.1; simp [bsAll, hbsL, hbsP, hbsR'] at this ⊢; omega, hperm3.2.trans (hsplit3_eq ▸ hpermSw), hpwAll, hre3⟩
                have hnext := (ih (len - (leftOut + 1)) (by omega) (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) none (limit - 1) isLess bsR
                  (ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ptsTo ancPtr ancDq ancBs ∗ F) post tailPost
                  (by omega) (by omega) (by omega) hbsR (by omega) trivial
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hPost rv _ ha hb hc)))
                  (fun rv bsR' h1 h2 h3 => by
                    rcases hcomb bsR' h1 h2 h3 with ⟨ha, hb, hc, hre⟩
                    refine Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) (Entails.trans (sepConj_mono hre (.refl _)) (hTail rv _ ha hb hc)))).1
                  (.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx))) vx1
                rw [split3_ptsTo hbsSw hlo hlen64]
                exact Entails.trans (by sep_perm : ((ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR) ∗ ptsTo (ab 0) .full scrOut ∗ emp) ∗ (ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) ⊢
                  ptsTo (ab 0) .full scrOut ∗ (ptsTo (ptr + BitVec.ofNat 64 (16 * (leftOut + 1))) .full bsR ∗ ptsTo ptr .full bsL ∗ ptsTo (ptr + BitVec.ofNat 64 (16 * leftOut)) .full bsP ∗ ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                  (Entails.trans (sepConj_mono htoAb (.refl _)) (Entails.trans (by dsimp only [ancOwnUsize]; sep_perm) hnext))
              refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                ab16Own ab ∗ (ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F)) ?_
              rw [ab16Own, sepOr_sepConj_left]; refine sepOr_elim ?_ ?_
              · have hreach := partition_le_buf_ok ext.symAddr ab (.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx))) vx1
                  ptr len pivIdx (.int .w64 isLess) (.int .w64 (BitVec.ofNat 64 (limit - 1))) bs (.uninit (ab 0) 16) (Or.inl rfl) hge33 hpiv hbs (hbs ▸ hvaPtr)
                have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                  quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                  (ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hreach
                  (fun nb nvs nrs m' ⟨leftOut, bsSw, scrOut, hlo, hbsSw, hscrOut, hpivSw, hpermSw, hLSw, hRSw, hJ, hm'⟩ => by
                    cases hJ; subst hm'; exact hcont22 leftOut bsSw scrOut hlo hbsSw hscrOut hpivSw hpermSw hLSw hRSw)
                  (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hJ, _⟩; cases hJ)
                exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗ _; sep_perm) hwp
              · rw [sepExists_sepConj_left]; refine sepExists_elim fun scr => ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hscr16 => ?_
                have hreach := partition_le_buf_ok ext.symAddr ab (.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx))) vx1
                  ptr len pivIdx (.int .w64 isLess) (.int .w64 (BitVec.ofNat 64 (limit - 1))) bs (.init (ab 0) .full scr) (Or.inr ⟨scr, hscr16, rfl⟩) hge33 hpiv hbs (hbs ▸ hvaPtr)
                have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
                  (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
                  quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _
                  (ptsTo ancPtr ancDq ancBs ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hreach
                  (fun nb nvs nrs m' ⟨leftOut, bsSw, scrOut, hlo, hbsSw, hscrOut, hpivSw, hpermSw, hLSw, hRSw, hJ, hm'⟩ => by
                    cases hJ; subst hm'; exact hcont22 leftOut bsSw scrOut hlo hbsSw hscrOut hpivSw hpermSw hLSw hRSw)
                  (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hJ, _⟩; cases hJ)
                exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo (ab 0) .full scr ∗ emp) ∗ _; sep_perm) hwp
            have hcmpBuf : BufReaches qsPfn ext.symAddr ab 0#64
                (fun out m' =>
                  m' = [.init ptr .full bs, .init ancPtr ancDq ancBs] ∧
                  ((u32UsizeLe pivVal ancVal ∧ out = .jump 22 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1,
                      .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                      .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ab 0), .int .w64 (ab 0 + 8#64),
                      .int .w64 112#64, .int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)),
                      .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] []) ∨
                   (out = .jump 30 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                      .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 ancPtr,
                      .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
                      .int .w64 (BitVec.ofNat 64 (16 * pivIdx)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] [])))
                20 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1,
                    .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                    .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 ancPtr,
                    .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64,
                    .int .w64 (BitVec.ofNat 64 (16 * pivIdx)), .int .w64 (ptr + BitVec.ofNat 64 (16 * len))] []
                [.init ptr .full bs, .init ancPtr ancDq ancBs] := by
              buf_enter; buf_pure
              buf_load 1; · exact buf_read_init_w32_0 ancPtr ancDq ancBs (by omega) (by omega)
              buf_load 0; · exact BufCell.read_init_w32 ptr .full bs (16 * pivIdx) (by omega) (by omega)
              buf_pure; buf_branch
              · rename_i hne
                have hne' : ancVal.1 ≠ pivVal.1 := by simpa [ancVal, pivVal, decodeU32UsizeAt] using hne
                buf_enter; buf_pure
                have hcmp : ((Arm64.word32OfBytesLE bs (16 * pivIdx)).ule (Arm64.word32OfBytesLE ancBs 0)) =
                    !@decide (u32UsizeLt ancVal pivVal) (decU32UsizeLt _ _) := by
                  simpa [ancVal, pivVal, decodeU32UsizeAt] using ule_u32Usize_ne ancVal pivVal hne'
                rw [hcmp]; by_cases hlt : u32UsizeLt ancVal pivVal
                · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; refine .done _ _ _ _ ?_; exact ⟨rfl, Or.inr rfl⟩
                · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte]; refine .done _ _ _ _ ?_
                  exact ⟨rfl, Or.inl ⟨(u32UsizeLe_iff_not_lt _ _).mpr hlt, rfl⟩⟩
              · rename_i heq
                have heq' : ancVal.1 = pivVal.1 := by simpa [ancVal, pivVal, decodeU32UsizeAt] using heq
                buf_enter; buf_pure
                buf_load 1; · exact BufCell.read_init_w64 ancPtr ancDq ancBs 8 (by omega) (by omega)
                buf_pure; rw [ptr_add_add]
                buf_load 0; · exact BufCell.read_init_w64 ptr .full bs (16 * pivIdx + 8) (by omega) (by omega)
                buf_pure
                have hcmp : ((Arm64.word64OfBytesLE ancBs 8).ult (Arm64.word64OfBytesLE bs (16 * pivIdx + 8))) =
                    @decide (u32UsizeLt ancVal pivVal) (decU32UsizeLt _ _) := by
                  rw [BitVec.ult_eq_decide]
                  exact decide_eq_decide.mpr (by
                    simp only [u32UsizeLt, heq', Nat.lt_irrefl, false_or, true_and]; rfl)
                rw [hcmp]; by_cases hlt : u32UsizeLt ancVal pivVal
                · simp only [hlt, decide_true, ↓reduceIte]; refine .done _ _ _ _ ?_; exact ⟨rfl, Or.inr rfl⟩
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; refine .done _ _ _ _ ?_
                  exact ⟨rfl, Or.inl ⟨(u32UsizeLe_iff_not_lt _ _).mpr hlt, rfl⟩⟩
            have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
              (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
              quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _ (ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hcmpBuf
              (fun nb nvs nrs m' ⟨hm', hdisj⟩ => by
                subst hm'
                rcases hdisj with ⟨hle, hJ⟩ | hJ
                · cases hJ; exact Entails.trans (by change (ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ emp) ∗ _ ⊢ _; sep_perm) (h22 hle)
                · cases hJ; exact Entails.trans (by change (ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ emp) ∗ _ ⊢ _; dsimp only [ancOwnUsize]; sep_perm) h30)
              (fun _ _ _ ⟨_, h⟩ => by rcases h with ⟨_, h⟩ | h <;> cases h)
            exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ ptsTo ancPtr ancDq ancBs ∗ emp) ∗ _; dsimp only [ancOwnUsize]; sep_perm) hwp
        have h19 : ∀ (pivIdx : Nat) (vx1 : Val), pivIdx < len →
            ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
              wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
                19 [.int .w64 (ptr + BitVec.ofNat 64 (16 * pivIdx)), vx1,
                    .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                    .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
                    .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := fun pivIdx vx1 hpiv => by
          funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
          funcm_steps
          exact h19_body pivIdx vx1 hpiv
        funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
        funcm_steps
        have hshl6 : BitVec.ofNat 64 (len / 8) <<< 6 = BitVec.ofNat 64 (64 * (len / 8)) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : len / 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 64 * (len / 8) < 2 ^ 64)]; omega
        have hmul112 : BitVec.ofNat 64 (len / 8) * 112#64 = BitVec.ofNat 64 (112 * (len / 8)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len / 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 112 * (len / 8) < 2 ^ 64)]
          rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
        rw [bv64_shr3 (by omega : len < 2 ^ 64), hshl6, hmul112]
        have hi1_eq : 64 * (len / 8) = 16 * (4 * (len / 8)) := by omega
        have hi2_eq : 112 * (len / 8) = 16 * (7 * (len / 8)) := by omega
        rw [hi1_eq, hi2_eq]
        by_cases h64 : 64 ≤ len
        · funcm_branch
          · funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
            funcm_steps
            have hp0 : ptr = ptr + BitVec.ofNat 64 (16 * 0) := by simp
            refine Entails.trans (by
              refine Entails.trans (by sep_perm : ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
                ptsTo ptr .full bs ∗ (ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F))
                (sepConj_mono (pure_sepConj_intro_left ⟨by simp [hp0.symm], hbs, hlen64, by omega, by omega, by omega, by omega, by omega, by omega, by omega, Nat.le_refl _, by omega, by omega, by omega⟩ (.refl _)) (.refl _)))
              (wpFuncM_call_intro (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
              _ (hMed ptr bs len 0 len 0 (4 * (len / 8)) (7 * (len / 8)) (len / 8) (Nat.div_le_div_right hlenMax)) fun rs => ?_)
            change _ ∗ ((∃ₛ _, _) ∗ _) ⊢ _
            rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun pivIdx => ?_
            rw [sepConj_comm, sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨_, hpiv, hrs⟩ => ?_
            subst hrs
            refine wpFuncM_undef_intro fun vx1 _ => ?_
            funcm_steps
            exact Entails.trans (by sep_perm) (h19_body pivIdx vx1 hpiv)
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
        · funcm_branch
          · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
          · have hreach := choose_pivot_inline_buf_ok ext.symAddr ab ptr len (4 * (len / 8)) (7 * (len / 8))
              (.int .w64 isLess) (.int .w64 (BitVec.ofNat 64 limit)) (.int .w64 (ancPtrUsize anc))
              (.int .w64 (ab 0)) (.int .w64 (ab 0 + 8#64)) (.int .w64 112#64) bs hbs hlen64 (by omega) (by omega) (by omega)
            have hwp := wpPromotedBlock_of_bufReaches (A := A) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab)
              (onExit := fun o _ => onExit o) (hSysFrame := arm64WpSyscall_frame_l .erased _ _) (raw := BufRawSem.empty)
              quicksortU32Usize_l2 qsPlan qsPlan_ok post tailPost _ (ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F) hreach
              (fun nb nvs nrs m' ⟨⟨pivIdx, hpiv, hJ⟩, hm'⟩ => by
                cases hJ; subst hm'
                exact Entails.trans (by change (ptsTo ptr .full bs ∗ emp) ∗ _ ⊢ _; sep_perm) (h19 pivIdx _ hpiv))
              (fun _ _ _ ⟨⟨_, _, h⟩, _⟩ => by cases h)
            exact Entails.trans (by change _ ⊢ (ptsTo ptr .full bs ∗ emp) ∗ _; sep_perm) hwp
    have hblk8 : 33 ≤ len →
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
            8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
               .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
               .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := fun hge33 => by
      funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
      funcm_steps
      exact hblk8_body hge33
    have hblk7_body : ∀ v0 v1 : Val,
        ptsTo ptr .full bs ∗ ancOwnUsize anc ∗ ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 ∗ F ⊢
          if (BitVec.ofNat 64 len).ult 33#64 = true then
            wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              1 [v0, v1, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len)] []
          else
            wpPromotedBlock A ext { tlsBase := 0#64 } ab (fun o _ => onExit o) quicksortU32Usize_l2 qsPlan post tailPost
              8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 len), .int .w64 isLess,
                 .int .w64 (BitVec.ofNat 64 limit), .int .w64 (ancPtrUsize anc),
                 .int .w64 (ab 0), .int .w64 (ab 0 + 8#64), .int .w64 112#64] [] := fun v0 v1 => by
      by_cases hge33 : 33 ≤ len
      · funcm_branch
        · exfalso; simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
        · exact hblk8 hge33
      · funcm_branch
        · exact Entails.trans (by sep_perm) (smallsort_ok ab hSort4 hSort8 v0 v1 ptr len bs (ancOwnUsize anc ∗ F) post tailPost (by omega) hbs
            (fun rv bs' h1 h2 h3 => Entails.trans (by sep_perm) (hPost rv bs' h1 h2 h3)))
        · exfalso; simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at *; omega
    refine ⟨fun v0 v1 => by
      funcm_enter <;> try exact arm64WpSyscall_frame_l .erased _ _
      funcm_steps
      exact hblk7_body v0 v1, hblk8_body, hblk7_body⟩

/-! ## 2. Canonical Atom Proof & Placement-Generic Public Exports -/

private theorem fnSpecAt_of_abiCallOk_pure
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {abi : AbiSpec} {spec : CallSpec} {P : MachineRegs → Prop}
    (hok : AbiCallOk onExit entry ctx abi spec.sig.flavor)
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed)
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ ⌜P rb⌝ ∗ abi.pre rb)
    (hpost : ∀ rb rb', P rb → abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  dsimp only [CallSpec.toAbiSpec]
  refine Reaches.mono_pre
    (Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
      (by sep_perm : ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P rb⌝ ∗ abi.pre rb) ⊢
        ⌜P rb⌝ ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abi.pre rb))
    (Reaches.pure_left fun hp =>
      Reaches.conseq (.refl _)
        (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => by
          refine pure_sepConj_elim_left fun hcs => ?_
          exact pure_sepConj_intro_left hcs
            (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hp)))))
        (hok rb cap hsp (Nat.le_trans hstack hcap)))

private theorem quicksortU32Usize_canon_id :
    quicksortU32UsizeCanonAtom.id = canonQuicksortU32UsizeAtomId := rfl

private theorem quicksortU32Usize_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (hStack : quicksortU32UsizeStackNeed limit len ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded quicksortU32UsizeCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded quicksortU32UsizeCanonAtom pl)
    (hSort8 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonSort8StableU32UsizeAtomId)
        (sort8StableU32UsizeSpec .full subBs 48))
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU32UsizeAtomId)
        (median3RecU32UsizeSpec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU32UsizeSym)
        (heapsortU32UsizeSpec subBs subLen 16))
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr canonSort4StableU32UsizeAtomId)
        (sort4StableU32UsizeSpec .full subBs 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortU32UsizeCanonAtom.id)
      (quicksortU32UsizeSpec bs len anc limit stackNeed) := by
  let medMax := median3StackNeed (len / 8)
  let ext : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr canonSort8StableU32UsizeAtomId
        else if s = 1 then pl.atomAddr canonMedian3RecU32UsizeAtomId
        else if s = 2 then pl.atomAddr canonQuicksortU32UsizeAtomId
        else if s = 3 then pl.symAddr ipnsortHeapsortU32UsizeSym
        else if s = 4 then pl.atomAddr canonSort4StableU32UsizeAtomId
        else pl.symAddr ipnsortPanicOnOrdViolationSym
      calls := fun s cc spec =>
        (s = 0 ∧ cc = 1 ∧ ∃ src dst scr bsSrc, bsSrc.length = 128 ∧
          spec = { cc := 1
                   pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst, .int .w64 scr]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 128 ∗ ptsToUninit scr 128
                   post := fun _ rs => ptsTo src .full bsSrc ∗ (∃ₛ bsDst : List (BitVec 8),
                     ⌜(∃ r, rs = [r]) ∧ bsDst.length = 128 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst) ∗ ptsToUninit scr 128 }) ∨
        (s = 1 ∧ cc = 2 ∧ ∃ b bs' sl lo hi ia ib ic n, n ≤ len / 8 ∧
          spec = { cc := 2
                   pre := fun a => ⌜a = [.int .w64 (b + BitVec.ofNat 64 (16 * ia)), .int .w64 (b + BitVec.ofNat 64 (16 * ib)), .int .w64 (b + BitVec.ofNat 64 (16 * ic)), .int .w64 (BitVec.ofNat 64 n)] ∧
                     bs'.length = 16 * sl ∧ 16 * sl < 2 ^ 64 ∧ n < 2 ^ 64 ∧ lo ≤ ia ∧ lo ≤ ib ∧ lo ≤ ic ∧ ia < hi ∧ ib < hi ∧ ic < hi ∧ hi ≤ sl ∧ ia + n ≤ hi ∧ ib + n ≤ hi ∧ ic + n ≤ hi⌝ ∗ ptsTo b .full bs'
                   post := fun _ rs => (∃ₛ idx : Nat, ⌜lo ≤ idx ∧ idx < hi ∧ rs = [.int .w64 (b + BitVec.ofNat 64 (16 * idx))]⌝) ∗ ptsTo b .full bs' }) ∨
        (s = 3 ∧ cc = 3 ∧ ∃ p n b,
          spec = { cc := 3
                   pre := fun a => ⌜a = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n)] ∧ b.length = 16 * n ∧ 16 * n < 2 ^ 64⌝ ∗ ptsTo p .full b
                   post := fun _ rs => ∃ₛ b' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ b'.length = 16 * n ∧ List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗ ptsTo p .full b' }) ∨
        (s = 4 ∧ cc = 3 ∧ ∃ src dst bsSrc, bsSrc.length = 64 ∧
          spec = { cc := 3
                   pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 64
                   post := fun _ rs => ptsTo src .full bsSrc ∗ ∃ₛ bsDst : List (BitVec 8),
                     ⌜(∃ r, rs = [r]) ∧ bsDst.length = 64 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst })
      callsInd := fun _ _ _ => False
      callConvs := quicksortU32Usize_ccTable }
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := quicksortU32Usize_l2, cc := 0 }
  let stackOf : Nat → SymId → Nat := fun d s =>
    if s = 2 then (if d = 0 then Nat.max 48 medMax else 880 * d + Nat.max 48 medMax)
    else if s = 0 then 48
    else if s = 1 then medMax
    else if s = 3 then 16
    else 0
  have hExtOk : ∀ d sym ccId cc sig spec,
      ext.calls sym ccId spec →
      ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf d sym) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) := by
    intro d sym ccId cc sig spec hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, src, dst, scr, bsSrc, h128, rfl⟩ |
                      ⟨rfl, rfl, b, bs', sl, lo, hi, ia, ib, ic, n, hnLe, rfl⟩ |
                      ⟨rfl, rfl, p, n, b, rfl⟩ |
                      ⟨rfl, rfl, src, dst, bsSrc, h64, rfl⟩
    · have hcc' : cc = (quicksortU32Usize_ccEntries[1]'(by decide)).2 := by
        simpa [ext, quicksortU32Usize_ccTable, quicksortU32Usize_ccEntries] using hcc.symm
      subst hcc'
      have hsig' : sig = CallSig.c 3 1 (stackOf d 0) .sysv := by
        dsimp [callConvToCallSig?, callConvToCallSigAux, quicksortU32Usize_ccEntries, arm64LocToRegLoc?] at hsig
        exact Option.some.inj hsig.symm
      subst hsig'
      have hOk := fnSpecAt_iff_abiCallOk.mp (hSort8 bsSrc)
      change ctx ⊢ FnSpecAt onExit (pl.atomAddr canonSort8StableU32UsizeAtomId) _
      exact fnSpecAt_of_abiCallOk_pure (P := fun rb => rb.x0 = src ∧ rb.x1 = dst ∧ rb.x2 = scr) hOk
        (Nat.le_refl 48)
        (fun rb => by
          change (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = [.int .w64 src, .int .w64 dst, .int .w64 scr]⌝ ∗
            ptsTo src .full bsSrc ∗ ptsToUninit dst 128 ∗ ptsToUninit scr 128) ⊢
            ⌜rb.x0 = src ∧ rb.x1 = dst ∧ rb.x2 = scr⌝ ∗
            (⌜bsSrc.length = 128⌝ ∗ ptsTo rb.x0 .full bsSrc ∗ ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x2 128)
          refine pure_sepConj_elim_left fun h => ?_
          injection h with h0 h'; injection h' with h1 h''; injection h'' with h2 _
          have h0' := val_int64_inj h0; have h1' := val_int64_inj h1; have h2' := val_int64_inj h2
          rw [h0', h1', h2']
          exact pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (pure_sepConj_intro_left h128 (.refl _)))
        (fun rb rb' ⟨h0', h1', h2'⟩ => by
          change (ptsTo rb.x0 .full bsSrc ∗
            (∃ₛ dstBs : List (BitVec 8),
              ⌜dstBs.length = 128 ∧ UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bsSrc) (decodeU32UsizeSlice dstBs)⌝ ∗
              ptsTo rb.x1 .full dstBs) ∗
            ptsToUninit rb.x2 128) ⊢
            (ptsTo src .full bsSrc ∗
            (∃ₛ bsDst : List (BitVec 8),
              ⌜(∃ r, [Val.int .w64 rb'.x0] = [r]) ∧ bsDst.length = 128 ∧
                List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧
                List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗
              ptsTo dst .full bsDst) ∗
            ptsToUninit scr 128)
          rw [h0', h1', h2']
          refine sepConj_mono (.refl _) (sepConj_mono (sepExists_elim fun bsDst =>
            pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_) (.refl _))
          rcases (unstableSortedByKey_u32UsizeKey_iff).mp h2 with ⟨hperm, hpw⟩
          refine Entails.trans ?_ (sepExists_intro _ bsDst)
          exact pure_sepConj_intro_left ⟨⟨_, rfl⟩, h1, hperm, hpw⟩ (.refl _))
    · have hcc' : cc = (quicksortU32Usize_ccEntries[2]'(by decide)).2 := by
        simpa [ext, quicksortU32Usize_ccTable, quicksortU32Usize_ccEntries] using hcc.symm
      subst hcc'
      have hsig' : sig = CallSig.c 4 1 (stackOf d 1) .sysv := by
        dsimp [callConvToCallSig?, callConvToCallSigAux, quicksortU32Usize_ccEntries, arm64LocToRegLoc?] at hsig
        exact Option.some.inj hsig.symm
      subst hsig'
      have hOk := fnSpecAt_iff_abiCallOk.mp (hMed3 b bs' sl lo hi ia ib ic n hnLe)
      change ctx ⊢ FnSpecAt onExit (pl.atomAddr canonMedian3RecU32UsizeAtomId) _
      exact fnSpecAt_of_abiCallOk_conseq (hok := hOk)
        (Nat.le_refl medMax)
        (fun rb => by
          change (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3] =
              [.int .w64 (b + BitVec.ofNat 64 (16 * ia)), .int .w64 (b + BitVec.ofNat 64 (16 * ib)),
               .int .w64 (b + BitVec.ofNat 64 (16 * ic)), .int .w64 (BitVec.ofNat 64 n)] ∧
            bs'.length = 16 * sl ∧ 16 * sl < 2 ^ 64 ∧ n < 2 ^ 64 ∧ lo ≤ ia ∧ lo ≤ ib ∧ lo ≤ ic ∧
            ia < hi ∧ ib < hi ∧ ic < hi ∧ hi ≤ sl ∧ ia + n ≤ hi ∧ ib + n ≤ hi ∧ ic + n ≤ hi⌝ ∗ ptsTo b .full bs') ⊢
            (⌜rb.x0 = b + BitVec.ofNat 64 (16 * ia) ∧ rb.x1 = b + BitVec.ofNat 64 (16 * ib) ∧
              rb.x2 = b + BitVec.ofNat 64 (16 * ic) ∧ rb.x3 = BitVec.ofNat 64 n ∧
              bs'.length = 16 * sl ∧ 16 * sl < 2 ^ 64 ∧ n < 2 ^ 64 ∧
              lo ≤ ia ∧ ia < hi ∧ ia + n ≤ hi ∧ lo ≤ ib ∧ ib < hi ∧ ib + n ≤ hi ∧
              lo ≤ ic ∧ ic < hi ∧ ic + n ≤ hi ∧ hi ≤ sl⌝ ∗ ptsTo b .full bs')
          exact pure_sepConj_elim_left fun ⟨h, hr⟩ => by
            injection h with h0 h'; injection h' with h1 h''; injection h'' with h2 h'''; injection h''' with h3 _
            rcases hr with ⟨hb, h16, hn64, hloA, hloB, hloC, hiaH, hibH, hicH, hhiS, hAn, hBn, hCn⟩
            exact pure_sepConj_intro_left
              ⟨val_int64_inj h0, val_int64_inj h1, val_int64_inj h2, val_int64_inj h3,
                hb, h16, hn64, hloA, hiaH, hAn, hloB, hibH, hBn, hloC, hicH, hCn, hhiS⟩ (.refl _))
        (fun _ rb' _ => by
          change (∃ₛ idx : Nat, ⌜lo ≤ idx ∧ idx < hi ∧ rb'.x0 = b + BitVec.ofNat 64 (16 * idx)⌝ ∗ ptsTo b .full bs') ⊢
            (∃ₛ idx : Nat, ⌜lo ≤ idx ∧ idx < hi ∧ [Val.int .w64 rb'.x0] = [.int .w64 (b + BitVec.ofNat 64 (16 * idx))]⌝) ∗ ptsTo b .full bs'
          refine sepExists_elim fun idx => pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
          refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ idx) (.refl _))
          exact pure_sepConj_intro_left ⟨h1, h2, by rw [h3]⟩ (.refl _))
    · have hcc' : cc = (quicksortU32Usize_ccEntries[3]'(by decide)).2 := by
        simpa [ext, quicksortU32Usize_ccTable, quicksortU32Usize_ccEntries] using hcc.symm
      subst hcc'
      have hsig' : sig = CallSig.c 2 1 (stackOf d 3) .sysv := by
        dsimp [callConvToCallSig?, callConvToCallSigAux, quicksortU32Usize_ccEntries, arm64LocToRegLoc?] at hsig
        exact Option.some.inj hsig.symm
      subst hsig'
      have hOk := fnSpecAt_iff_abiCallOk.mp (hHeap b n)
      change ctx ⊢ FnSpecAt onExit (pl.symAddr ipnsortHeapsortU32UsizeSym) _
      exact fnSpecAt_of_abiCallOk_pure (P := fun rb => rb.x0 = p) hOk
        (Nat.le_refl 16)
        (fun rb => by
          change (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1] = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n)] ∧
            b.length = 16 * n ∧ 16 * n < 2 ^ 64⌝ ∗ ptsTo p .full b) ⊢
            ⌜rb.x0 = p⌝ ∗ (⌜rb.x1 = BitVec.ofNat 64 n ∧ b.length = 16 * n ∧ 16 * n < 2 ^ 64⌝ ∗ ptsTo rb.x0 .full b)
          refine pure_sepConj_elim_left fun ⟨h, hbl, h16⟩ => ?_
          injection h with h0 h'; injection h' with h1 _
          have h0' := val_int64_inj h0; have h1' := val_int64_inj h1
          rw [h0', h1']
          exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left ⟨rfl, hbl, h16⟩ (.refl _)))
        (fun rb rb' h0' => by
          change (∃ₛ b' : List (BitVec 8),
            ⌜b'.length = 16 * n ∧ UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice b) (decodeU32UsizeSlice b')⌝ ∗
            ptsTo rb.x0 .full b') ⊢
            (∃ₛ b' : List (BitVec 8),
              ⌜(∃ r, [Val.int .w64 rb'.x0] = [r]) ∧ b'.length = 16 * n ∧
                List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧
                List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗
              ptsTo p .full b')
          rw [h0']
          refine sepExists_elim fun b' => pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
          rcases (unstableSortedByKey_u32UsizeKey_iff).mp h2 with ⟨hperm, hpw⟩
          refine Entails.trans ?_ (sepExists_intro _ b')
          exact pure_sepConj_intro_left ⟨⟨_, rfl⟩, h1, hperm, hpw⟩ (.refl _))
    · have hcc' : cc = (quicksortU32Usize_ccEntries[3]'(by decide)).2 := by
        simpa [ext, quicksortU32Usize_ccTable, quicksortU32Usize_ccEntries] using hcc.symm
      subst hcc'
      have hsig' : sig = CallSig.c 2 1 (stackOf d 4) .sysv := by
        dsimp [callConvToCallSig?, callConvToCallSigAux, quicksortU32Usize_ccEntries, arm64LocToRegLoc?] at hsig
        exact Option.some.inj hsig.symm
      subst hsig'
      have hOk := fnSpecAt_iff_abiCallOk.mp (hSort4 bsSrc)
      change ctx ⊢ FnSpecAt onExit (pl.atomAddr canonSort4StableU32UsizeAtomId) _
      exact fnSpecAt_of_abiCallOk_pure (P := fun rb => rb.x0 = src ∧ rb.x1 = dst) hOk
        (Nat.le_refl 0)
        (fun rb => by
          change (⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1] = [.int .w64 src, .int .w64 dst]⌝ ∗
            ptsTo src .full bsSrc ∗ ptsToUninit dst 64) ⊢
            ⌜rb.x0 = src ∧ rb.x1 = dst⌝ ∗ (⌜bsSrc.length = 64⌝ ∗ ptsTo rb.x0 .full bsSrc ∗ ptsToUninit rb.x1 64)
          refine pure_sepConj_elim_left fun h => ?_
          injection h with h0 h'; injection h' with h1 _
          have h0' := val_int64_inj h0; have h1' := val_int64_inj h1
          rw [h0', h1']
          exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (pure_sepConj_intro_left h64 (.refl _)))
        (fun rb rb' ⟨h0', h1'⟩ => by
          change (ptsTo rb.x0 .full bsSrc ∗
            ∃ₛ dstBs : List (BitVec 8),
              ⌜dstBs.length = 64 ∧ UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bsSrc) (decodeU32UsizeSlice dstBs)⌝ ∗
              ptsTo rb.x1 .full dstBs) ⊢
            (ptsTo src .full bsSrc ∗
            ∃ₛ bsDst : List (BitVec 8),
              ⌜(∃ r, [Val.int .w64 rb'.x0] = [r]) ∧ bsDst.length = 64 ∧
                List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧
                List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗
              ptsTo dst .full bsDst)
          rw [h0', h1']
          refine sepConj_mono (.refl _) (sepExists_elim fun bsDst =>
            pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_)
          rcases (unstableSortedByKey_u32UsizeKey_iff).mp h2 with ⟨hperm, hpw⟩
          refine Entails.trans ?_ (sepExists_intro _ bsDst)
          exact pure_sepConj_intro_left ⟨⟨_, rfl⟩, h1, hperm, hpw⟩ (.refl _))
  have htop96 : frameChunksTopNonAllocaBytes quicksortU32Usize_hints.chunks = 96 := by decide
  have hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf .sysv :=
    arm64ProgLinkedDepth_single (sym := 2) (ccId := 0) (cc := quicksortU32Usize_cc) (fn := quicksortU32Usize_l2)
      hExtOk rfl fun d envCtx hSym _ hCc hEnvCalls => by
      let mcs := stackOf d 2
      have hL := (quicksortU32Usize_lowerSoundWith onExit pl ctx envCtx mcs (fun desc => stackOf d desc.sym) hCode hVen
        (fun desc hmem => by
          simp only [quicksortU32Usize_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [mcs, stackOf, Nat.max_def]; by_cases hd : d = 0 <;> simp [hd] <;> split <;> omega))
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [quicksortU32Usize_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 2 0 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            simpa [ext, LinkPlacement.resolveTarget, ipnsortHeapsortU32UsizeSym] using
              hEnvCalls 3 3 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_atom_zero]
            exact hEnvCalls 4 3 calleeCc sig spec hcc hsig hcall
          · refine ⟨rfl, ?_⟩
            simpa [ext, LinkPlacement.resolveTarget, ipnsortPanicOnOrdViolationSym] using
              hEnvCalls 5 4 calleeCc sig spec hcc hsig hcall)
        (fun desc hmem hjump _ => by
          simp only [quicksortU32Usize_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rw [htop96]
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (try (exfalso; revert hjump; decide +kernel))
          all_goals (simp [stackOf]))).forget
      rw [show quicksortU32Usize_hints.frameSize + mcs = stackOf (d + 1) 2 by
        dsimp only [quicksortU32Usize_hints, mcs, stackOf]; by_cases hd : d = 0 <;> simp [hd] <;> omega] at hL
      exact hL
  have hRec : ∀ (d : Nat) (ptr : BitVec 64) (subLen : Nat) (subAnc : PairAncPivot) (x3 isLess : BitVec 64) (subBs : List (BitVec 8)),
      subLen ≤ len → subBs.length = 16 * subLen → 16 * subLen < 2 ^ 64 →
      x3.truncate 32 = BitVec.ofNat 32 d → d < 2 ^ 32 → ancValidUsize subAnc subBs →
      ptsTo ptr .full subBs ∗ ancOwnUsize subAnc ⊢
        wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) (d + 1) 2 0
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 subLen), .int .w64 (ancPtrUsize subAnc), .int .w64 x3, .int .w64 isLess]
          (fun rs => (∃ₛ bs' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ bs'.length = 16 * subLen ∧ List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice subBs) ∧
            List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs')⌝ ∗ ptsTo ptr .full bs') ∗ ancOwnUsize subAnc) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro ptr subLen subAnc x3 isLess subBs hsubLe hbs hlen64 hx3 hd32 hanc
      refine wpProgCallN_enter (A := arm64V4Arch) (P := P) (sym := 2)
        (mf := { fn := quicksortU32Usize_l2, cc := 0 }) (MidProg.lookup_add_eq MidProg.empty 2 _) rfl fun ab _ => ?_
      rw [midAllocaRes_eq_boundedAllocas]
      let kPost : List Val → SepProp := fun rs =>
        (∃ₛ bs' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ bs'.length = 16 * subLen ∧ List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice subBs) ∧
          List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs')⌝ ∗ ptsTo ptr .full bs') ∗ ancOwnUsize subAnc
      let args0 : List Val := [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 subLen), .int .w64 (ancPtrUsize subAnc), .int .w64 x3, .int .w64 isLess]
      refine wpFnTerm_of_wpPromotedBlock (A := progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d)
        (envCtx := ext) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
        quicksortU32Usize_l2 qsPlan qsPlan_ok (ptsTo ptr .full subBs ∗ ancOwnUsize subAnc) kPost kPost args0 ?_
      have hHeapC : ∀ p n b,
          (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 3 3
            { cc := 3
              pre := fun a => ⌜a = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n)] ∧ b.length = 16 * n ∧ 16 * n < 2 ^ 64⌝ ∗ ptsTo p .full b
              post := fun _ rs => ∃ₛ b' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ b'.length = 16 * n ∧ List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗ ptsTo p .full b' } :=
        fun p n b a => wpProgCallN_ext (F := emp) (by simp [P, MidProg.add]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, n, b, rfl⟩)))
          (by change _ ⊢ _ ∗ emp; sep_frame) (fun _ => by change _ ∗ emp ⊢ _; sep_frame)
      have hMedC : ∀ b bs' sl lo hi ia ib ic n, n ≤ len / 8 →
          (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 1 2
            { cc := 2
              pre := fun a => ⌜a = [.int .w64 (b + BitVec.ofNat 64 (16 * ia)), .int .w64 (b + BitVec.ofNat 64 (16 * ib)), .int .w64 (b + BitVec.ofNat 64 (16 * ic)), .int .w64 (BitVec.ofNat 64 n)] ∧
                bs'.length = 16 * sl ∧ 16 * sl < 2 ^ 64 ∧ n < 2 ^ 64 ∧ lo ≤ ia ∧ lo ≤ ib ∧ lo ≤ ic ∧ ia < hi ∧ ib < hi ∧ ic < hi ∧ hi ≤ sl ∧ ia + n ≤ hi ∧ ib + n ≤ hi ∧ ic + n ≤ hi⌝ ∗ ptsTo b .full bs'
              post := fun _ rs => (∃ₛ idx : Nat, ⌜lo ≤ idx ∧ idx < hi ∧ rs = [.int .w64 (b + BitVec.ofNat 64 (16 * idx))]⌝) ∗ ptsTo b .full bs' } :=
        fun b bs' sl lo hi ia ib ic n hn a => wpProgCallN_ext (F := emp) (by simp [P, MidProg.add]) (Or.inr (Or.inl ⟨rfl, rfl, b, bs', sl, lo, hi, ia, ib, ic, n, hn, rfl⟩))
          (by change _ ⊢ _ ∗ emp; sep_frame) (fun _ => by change _ ∗ emp ⊢ _; sep_frame)
      have hSort4C : ∀ src dst bsSrc, bsSrc.length = 64 →
          (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 4 3
            { cc := 3
              pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 64
              post := fun _ rs => ptsTo src .full bsSrc ∗ ∃ₛ bsDst : List (BitVec 8),
                ⌜(∃ r, rs = [r]) ∧ bsDst.length = 64 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst } :=
        fun src dst bsSrc h64 a => wpProgCallN_ext (F := emp) (by simp [P, MidProg.add]) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, src, dst, bsSrc, h64, rfl⟩)))
          (by change _ ⊢ _ ∗ emp; sep_frame) (fun _ => by change _ ∗ emp ⊢ _; sep_frame)
      have hSort8C : ∀ src dst scr bsSrc, bsSrc.length = 128 →
          (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 0 1
            { cc := 1
              pre := fun a => ⌜a = [.int .w64 src, .int .w64 dst, .int .w64 scr]⌝ ∗ ptsTo src .full bsSrc ∗ ptsToUninit dst 128 ∗ ptsToUninit scr 128
              post := fun _ rs => ptsTo src .full bsSrc ∗ (∃ₛ bsDst : List (BitVec 8),
                ⌜(∃ r, rs = [r]) ∧ bsDst.length = 128 ∧ List.Perm (decodeU32UsizeSlice bsDst) (decodeU32UsizeSlice bsSrc) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bsDst)⌝ ∗ ptsTo dst .full bsDst) ∗ ptsToUninit scr 128 } :=
        fun src dst scr bsSrc h128 a => wpProgCallN_ext (F := emp) (by simp [P, MidProg.add]) (Or.inl ⟨rfl, rfl, src, dst, scr, bsSrc, h128, rfl⟩)
          (by change _ ⊢ _ ∗ emp; sep_frame) (fun _ => by change _ ∗ emp ⊢ _; sep_frame)
      have hRecC : ∀ p n a lim il b, lim < d → n ≤ len →
          (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).hasCall ext 2 0
            { cc := 0
              pre := fun args => ⌜args = [.int .w64 p, .int .w64 (BitVec.ofNat 64 n), .int .w64 (ancPtrUsize a), .int .w64 (BitVec.ofNat 64 lim), .int .w64 il] ∧
                b.length = 16 * n ∧ 16 * n < 2 ^ 64 ∧ lim < 2 ^ 32 ∧ ancValidUsize a b⌝ ∗ ptsTo p .full b ∗ ancOwnUsize a
              post := fun _ rs => (∃ₛ b' : List (BitVec 8), ⌜(∃ r, rs = [r]) ∧ b'.length = 16 * n ∧ List.Perm (decodeU32UsizeSlice b') (decodeU32UsizeSlice b) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice b')⌝ ∗ ptsTo p .full b') ∗ ancOwnUsize a } := by
        intro p n a lim il b hlim hnLe args
        refine pure_sepConj_elim_left fun ⟨hargs, h1, h2, h3, h4⟩ => ?_; subst hargs
        have htr : (BitVec.ofNat 64 lim).truncate 32 = BitVec.ofNat 32 lim := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h3]
        exact Entails.trans (ih lim hlim p n a (BitVec.ofNat 64 lim) il b hnLe h1 h2 htr h3 h4)
          (wpProgCallN_mono_depth arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) (by omega : lim + 1 ≤ d) 2 0 _ _)
      have hPost : ∀ (rv : Val) (bs' : List (BitVec 8)), bs'.length = 16 * subLen →
          List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice subBs) →
          List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs') →
          ptsTo ptr .full bs' ∗ ancOwnUsize subAnc ∗ emp ⊢ kPost [rv] := fun rv bs' h1 h2 h3 => by
        dsimp only [kPost]
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro (fun bs' => ⌜(∃ r, ([rv] : List Val) = [r]) ∧ bs'.length = 16 * subLen ∧ List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice subBs) ∧ List.Pairwise u32UsizeLe (decodeU32UsizeSlice bs')⌝ ∗ ptsTo ptr .full bs') bs') (.refl _))
        refine Entails.trans (by sep_perm : ptsTo ptr .full bs' ∗ ancOwnUsize subAnc ∗ emp ⊢ ptsTo ptr .full bs' ∗ ancOwnUsize subAnc)
          (sepConj_mono (pure_sepConj_intro_left ⟨⟨rv, rfl⟩, h1, h2, h3⟩ (.refl _)) (.refl _))
      have hKeptToAb : planKeptRes arm64V4Arch.logic quicksortU32Usize_l2.allocas qsPlan ab ⊢
          ab16Own ab ∗ ptsToUninit (ab 0 + 16#64) 768 := by
        change (ptsToUninit (ab 0 + BitVec.ofNat 64 0) 784 ∗ emp) ∗ emp ⊢ _
        rw [show ab 0 + BitVec.ofNat 64 0 = ab 0 by simp, AtomSep.ptsToUninit_split (ab 0) 16 768 (by omega)]
        exact Entails.trans (by sep_perm) (sepConj_mono (ab16Own_of_uninit ab) (.refl _))
      haveI : V4ArchSysFrame (progArchN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) d) :=
        instV4ArchSysFrameProgArchN arm64V4Arch P ext { tlsBase := 0#64 } (fun o _ => onExit o) d
      funcm_enter <;> try exact (instV4ArchSysFrameProgArchN arm64V4Arch P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).sysFrame
      funcm_steps
      by_cases hge33 : 33 ≤ subLen
      · funcm_branch
        · funcm_enter <;> try exact (instV4ArchSysFrameProgArchN arm64V4Arch P ext { tlsBase := 0#64 } (fun o _ => onExit o) d).sysFrame
          funcm_steps
          have htr : (x3.truncate 32).zeroExtend 64 = BitVec.ofNat 64 d := by
            rw [hx3]; apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
          have htr32 : x3.truncate 32 = (BitVec.ofNat 64 d).truncate 32 := by
            rw [hx3]; apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt hd32]
          rw [htr, htr32]
          refine Entails.trans (sepConj_mono (.refl _) hKeptToAb)
            (Entails.trans ?_
              ((qs_loop_ok ab len hHeapC hMedC hSort4C hSort8C hRecC subLen ptr subAnc d isLess subBs emp kPost kPost hsubLe (Nat.le_refl _) hd32 hbs hlen64 hanc hPost hPost).2.1 hge33))
          rw [sepConj_emp]; sep_perm
        · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : subLen < 2 ^ 64)] at *; omega
      · funcm_branch
        · exfalso; simp only [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : subLen < 2 ^ 64)] at *; omega
        · exact Entails.trans (sepConj_mono (.refl _) hKeptToAb)
            (Entails.trans (by sep_perm)
              (smallsort_ok ab hSort4C hSort8C (.int .w64 ptr) (.int .w64 (BitVec.ofNat 64 subLen)) ptr subLen subBs (ancOwnUsize subAnc ∗ emp) kPost kPost (by omega) hbs (fun rv bs' h1 h2 h3 => Entails.trans (by sep_perm) (hPost rv bs' h1 h2 h3))))
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 _] =>
          ⌜a1 = BitVec.ofNat 64 len ∧ a3.truncate 32 = BitVec.ofNat 32 limit ∧
            limit < 2 ^ 32 ∧ bs.length = 16 * len ∧ 16 * len < 2 ^ 64⌝ ∗
          ptsTo a0 .full bs ∗ ancPivotU32UsizeRes anc bs a2
        | _ => ⌜False⌝
      post := fun args _ =>
        match args with
        | [.int .w64 a0, .int .w64 _, .int .w64 a2, .int .w64 _, .int .w64 _] =>
          ∃ₛ bs' : List (BitVec 8),
            ⌜bs'.length = 16 * len ∧
              UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs')⌝ ∗
            ptsTo a0 .full bs' ∗ ancPivotU32UsizeRes anc bs a2
        | _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := 2) (ccId := 0) (cc := quicksortU32Usize_cc)
    (sig := CallSig.c 5 1 (stackOf (limit + 1) 2) .sysv)
    (spec := v4Spec)
    (limit + 1) rfl rfl (fun args => by
      dsimp only [v4Spec]
      split
      · rename_i a0 a1 a2 a3 a4
        refine pure_sepConj_elim_left fun ⟨hLen1, hLimEq, hLimB, hbsLen, hLen64⟩ => ?_
        subst hLen1
        refine Entails.trans (sepConj_mono (.refl _) (ancPivotU32UsizeRes_to_split anc bs a2)) ?_
        refine Entails.trans (by sep_perm : ptsTo a0 .full bs ∗ (⌜a2 = ancPtrUsize anc ∧ ancValidUsize anc bs⌝ ∗ ancOwnUsize anc) ⊢
            ⌜a2 = ancPtrUsize anc ∧ ancValidUsize anc bs⌝ ∗ (ptsTo a0 .full bs ∗ ancOwnUsize anc))
          (pure_sepConj_elim_left fun ⟨ha2, hAncV⟩ => ?_)
        subst ha2
        refine Entails.trans (hRec limit a0 len anc a3 a4 bs (Nat.le_refl _) hbsLen hLen64 hLimEq hLimB hAncV) ?_
        refine wpProgCallN_mono_k arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) (limit + 1)
          (fun rs => ?_) _ _ _
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun bs' => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨⟨_, hrs⟩, hbs', hperm, hpw⟩ => ?_
        subst hrs
        have hUnst : UnstableSortedByKey u32UsizeKey (decodeU32UsizeSlice bs) (decodeU32UsizeSlice bs') :=
          (unstableSortedByKey_u32UsizeKey_iff).mpr ⟨hperm, hpw⟩
        refine Entails.trans (sepConj_mono (.refl _) (ancPivotU32UsizeRes_of_split anc bs (ancPtrUsize anc) rfl hAncV)) ?_
        refine Entails.trans ?_ (sepExists_intro _ bs')
        exact pure_sepConj_intro_left ⟨hbs', hUnst⟩ (.refl _)
      · exact pure_elim False.elim)
  have hStackEq : stackOf (limit + 1) 2 ≤ stackNeed := by
    change 880 * (limit + 1) + Nat.max 48 medMax ≤ stackNeed
    unfold quicksortU32UsizeStackNeed at hStack
    dsimp only [medMax]
    omega
  change ctx ⊢ FnSpecAt onExit (ext.symAddr 2) _
  exact fnSpecAt_of_abiCallOk_conseq (hok := hAbi)
    (by dsimp [quicksortU32UsizeSpec, V4CallSpec.toCallSpec, CallSpec.toAbiSpec, CallSig.c, CallSpec.fn5_void]; exact hStackEq)
    (fun rb => by
      dsimp only [quicksortU32UsizeSpec, V4CallSpec.toCallSpec, CallSpec.toAbiSpec, v4Spec,
        CallSig.c, CallSig.readArgs, RegLoc.gprs, CallSpec.fn5_void, CallSpec.a64,
        CallSpec.listGetD, AbiVal.as64, RegLoc.read, abiValToValExact, List.map, List.take, List.finRange]
      exact .refl _)
    (fun rb rb' _ => by
      dsimp only [quicksortU32UsizeSpec, V4CallSpec.toCallSpec, CallSpec.toAbiSpec, v4Spec,
        CallSig.c, CallSig.readArgs, CallSig.readRets, RegLoc.gprs, CallSpec.fn5_void,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, RegLoc.read, abiValToValExact, List.map, List.take, List.finRange]
      exact .refl _)

/-- Placement-generic `FnSpecAt` for any code atom matching Rust 1.98.1
    `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>`. -/
public theorem ruststd_quicksort_u32_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (sort8Id median3Id sort4Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (hMatch : isQuicksortU32UsizeAtom atom sort8Id median3Id sort4Id heapsortSym panicSym = true)
    (hStack : quicksortU32UsizeStackNeed limit len ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8Id) (sort8StableU32UsizeSpec .full subBs 48))
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32UsizeSpec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32UsizeSpec subBs subLen 16))
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort4Id) (sort4StableU32UsizeSpec .full subBs 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (quicksortU32UsizeSpec bs len anc limit stackNeed) := by
  let idMap := ipnsortIdMap4
    canonQuicksortU32UsizeAtomId atom.id
    canonSort8StableU32UsizeAtomId sort8Id
    canonMedian3RecU32UsizeAtomId median3Id
    canonSort4StableU32UsizeAtomId sort4Id
  let symMap := quicksortSymMap ipnsortHeapsortU32UsizeSym heapsortSym panicSym
  simp only [isQuicksortU32UsizeAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  have hid : atom.id = idMap quicksortU32UsizeCanonAtom.id := by
    rw [quicksortU32Usize_canon_id]
    simp [idMap, ipnsortIdMap4]
  have hSort8Id : idMap canonSort8StableU32UsizeAtomId = sort8Id := by
    simp [idMap, ipnsortIdMap4, canonQuicksortU32UsizeAtomId, canonSort8StableU32UsizeAtomId]
  have hMedId : idMap canonMedian3RecU32UsizeAtomId = median3Id := by
    simp [idMap, ipnsortIdMap4, canonQuicksortU32UsizeAtomId, canonSort8StableU32UsizeAtomId,
      canonMedian3RecU32UsizeAtomId]
  have hSort4Id : idMap canonSort4StableU32UsizeAtomId = sort4Id := by
    simp [idMap, ipnsortIdMap4, canonQuicksortU32UsizeAtomId, canonSort8StableU32UsizeAtomId,
      canonMedian3RecU32UsizeAtomId, canonSort4StableU32UsizeAtomId]
  have hHeapS : symMap ipnsortHeapsortU32UsizeSym = heapsortSym := by
    simp [symMap, quicksortSymMap, ipnsortHeapsortU32UsizeSym]
  have hCode' : ctx ⊢ CodeAtomLoaded quicksortU32UsizeCanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hid (by decide) hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded quicksortU32UsizeCanonAtom (pullPlacement0 pl idMap symMap) :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hid hRels)
  have hRes := quicksortU32Usize_canon_fnSpecAt
    (pl := pullPlacement0 pl idMap symMap) bs len anc limit stackNeed
    hStack hCode' hVen'
    (fun subBs => by simpa [pullPlacement0, hSort8Id] using hSort8 subBs)
    (fun base subBs subLen lo hi iA iB iC n hn => by
      simpa [pullPlacement0, hMedId] using hMed3 base subBs subLen lo hi iA iB iC n hn)
    (fun subBs subLen => by simpa [pullPlacement0, hHeapS] using hHeap subBs subLen)
    (fun subBs => by simpa [pullPlacement0, hSort4Id] using hSort4 subBs)
  simpa [pullPlacement0, ← hid] using hRes

/-- Placement-generic `AbiCallOk` export for any code atom matching Rust 1.98.1
    `core::slice::sort::unstable::quicksort::quicksort<(u32, usize)>`. -/
public theorem ruststd_quicksort_u32_usize_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (sort8Id median3Id sort4Id : AtomId) (heapsortSym : String)
    (panicSym : String := ipnsortPanicOnOrdViolationSym)
    (bs : List (BitVec 8)) (len : Nat) (anc : PairAncPivot) (limit stackNeed : Nat)
    (hMatch : isQuicksortU32UsizeAtom atom sort8Id median3Id sort4Id heapsortSym panicSym = true)
    (hStack : quicksortU32UsizeStackNeed limit len ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8Id) (sort8StableU32UsizeSpec .full subBs 48))
    (hMed3 : ∀ (base : BitVec 64) (subBs : List (BitVec 8)) (subLen lo hi iA iB iC n : Nat),
      n ≤ len / 8 →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr median3Id)
        (median3RecU32UsizeSpec .full base subBs subLen lo hi iA iB iC n (median3StackNeed (len / 8))))
    (hHeap : ∀ (subBs : List (BitVec 8)) (subLen : Nat),
      ctx ⊢ FnSpecAt onExit (pl.symAddr heapsortSym) (heapsortU32UsizeSpec subBs subLen 16))
    (hSort4 : ∀ (subBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.atomAddr sort4Id) (sort4StableU32UsizeSpec .full subBs 0)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (quicksortU32UsizeSpec bs len anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_quicksort_u32_usize_fnSpecAt atom sort8Id median3Id sort4Id heapsortSym panicSym
      bs len anc limit stackNeed hMatch hStack hCode hVen hSort8 hMed3 hHeap hSort4)

end VerifiedLibraries.RustStd.Sort
