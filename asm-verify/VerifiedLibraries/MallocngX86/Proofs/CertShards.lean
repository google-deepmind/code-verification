/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.Cert

/-!
# Sharded X86 V5 Certificate Stack-Budget Monotonicity Helpers

Provides O(1) stack-budget monotonicity lemmas (`checkX86AtomCertHeader_mono_stackNeed`,
`checkX86AtomCertHeaderTailAlloca_mono_stackNeed`, `checkX86AtomCertShard_mono_stackNeed`,
and 4-shard / 6-shard `L0L1BlocksOk` combinators) so sharded `X86AtomCert` certificates can
raise `cert.stackNeed` for arbitrary caller/callee stack budgets without re-running `decide`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open ProofLib.V4 ProofLib.V4.L1 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering

private theorem checkInsnStream_with_stackNeed (cert : X86AtomCert) (s : Nat) (lm : LeakModel)
    (cc : CallConv X86Loc) (curOff : BitVec 64) (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (remOps : List Op) (term : Term) (stream : List (List (BitVec 8) × BitVec 64)) :
    checkInsnStream { cert with stackNeed := s } lm cc curOff m depth fs remOps term stream =
      checkInsnStream cert lm cc curOff m depth fs remOps term stream := by
  induction stream generalizing curOff m depth fs remOps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨_, _⟩; unfold checkInsnStream
      have hF : (fun a b c d e => checkInsnStream { cert with stackNeed := s } lm cc a b c d e term rest) =
          (fun a b c d e => checkInsnStream cert lm cc a b c d e term rest) := by
        funext a b c d e; exact ih a b c d e
      rw [hF]; rfl

private theorem checkZipIdx_congr {α β : Type} {f g : α → Nat → β → Bool}
    (h : ∀ a idx b, f a idx b = g a idx b) :
    ∀ idx xs ys, ListForall2.checkZipIdx f idx xs ys = ListForall2.checkZipIdx g idx xs ys
  | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => rfl
  | idx, x :: xs, y :: ys => by
      simp only [ListForall2.checkZipIdx, h, checkZipIdx_congr h (idx + 1) xs ys]

public section

theorem checkX86AtomCertHeader_mono_stackNeed {cert : X86AtomCert} {lm : LeakModel} {s : Nat}
    (hHdr : checkX86AtomCertHeader cert lm = true) (hle : cert.stackNeed ≤ s) :
    checkX86AtomCertHeader { cert with stackNeed := s } lm = true := by
  dsimp only [checkX86AtomCertHeader] at hHdr ⊢
  cases hcc : x86CertCallConvTable.lookup cert.ccId with
  | none => simp [hcc] at hHdr
  | some _ =>
      simp only [hcc, Bool.and_eq_true, decide_eq_true_eq] at hHdr ⊢
      rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, Nat.le_trans h4 hle⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

theorem checkX86AtomCertHeaderTailAlloca_mono_stackNeed {cert : X86AtomCert} {lm : LeakModel} {s : Nat}
    (hHdr : checkX86AtomCertHeaderTailAlloca cert lm = true) (hle : cert.stackNeed ≤ s) :
    checkX86AtomCertHeaderTailAlloca { cert with stackNeed := s } lm = true := by
  dsimp only [checkX86AtomCertHeaderTailAlloca] at hHdr ⊢
  cases hcc : x86CertCallConvTable.lookup cert.ccId with
  | none => simp [hcc] at hHdr
  | some _ =>
      simp only [hcc, Bool.and_eq_true, decide_eq_true_eq] at hHdr ⊢
      rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, Nat.le_trans h4 hle⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

theorem checkX86AtomCertShard_mono_stackNeed {cert : X86AtomCert} {lm : LeakModel}
    {start count s : Nat}
    (hS : checkX86AtomCertShard cert lm start count = true) :
    checkX86AtomCertShard { cert with stackNeed := s } lm start count = true := by
  unfold checkX86AtomCertShard ProofLib.V4.L1.checkL0L1Slice at hS ⊢
  rw [checkZipIdx_congr
    (g := fun mb idx blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn idx mb blk)
    (fun _ _ _ => by
      dsimp only [x86AtomCheckData, checkX86Block]
      cases x86CertCallConvTable.lookup cert.ccId with
      | none => rfl
      | some _ => simp only [checkInsnStream_with_stackNeed]; rfl)]
  exact hS

theorem list_slice_append_eq {α : Type} (xs : List α) (a b c : Nat) :
    List.take b (List.drop a xs) ++ List.take c (List.drop (a + b) xs) =
      List.take (b + c) (List.drop a xs) := by
  rw [List.take_add, List.drop_drop]

private theorem l0L1Slice_concat {cert : X86AtomCert} {lm : LeakModel} {a b c : Nat}
    (hLen : a + b ≤ cert.machCfg.blocks.length)
    (h1 : ListForall2 (fun p blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn p.snd p.fst blk = true)
      ((List.take b (List.drop a cert.machCfg.blocks)).zipIdx a)
      (List.take b (List.drop a cert.l1Fn.blocks)))
    (h2 : ListForall2 (fun p blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn p.snd p.fst blk = true)
      ((List.take c (List.drop (a + b) cert.machCfg.blocks)).zipIdx (a + b))
      (List.take c (List.drop (a + b) cert.l1Fn.blocks))) :
    ListForall2 (fun p blk => (x86AtomCheckData cert lm).checkBlock cert.machCfg cert.l1Fn p.snd p.fst blk = true)
      ((List.take (b + c) (List.drop a cert.machCfg.blocks)).zipIdx a)
      (List.take (b + c) (List.drop a cert.l1Fn.blocks)) := by
  have hCat := ListForall2.append_zipIdx (a + b) h1 h2 (by simp; omega)
  rw [list_slice_append_eq, list_slice_append_eq] at hCat
  exact hCat

theorem l0L1BlocksOk_of_4shards {cert : X86AtomCert} {lm : LeakModel}
    {n0 n1 n2 n3 : Nat}
    (hLenM : cert.machCfg.blocks.length = n0 + n1 + n2 + n3)
    (hLenL : cert.l1Fn.blocks.length = n0 + n1 + n2 + n3)
    (h0 : checkX86AtomCertShard cert lm 0 n0 = true)
    (h1 : checkX86AtomCertShard cert lm n0 n1 = true)
    (h2 : checkX86AtomCertShard cert lm (n0 + n1) n2 = true)
    (h3 : checkX86AtomCertShard cert lm (n0 + n1 + n2) n3 = true) :
    L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn := by
  have hB0 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn 0 n0 h0
  have hB1 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn n0 n1 h1
  have hB2 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1) n2 h2
  have hB3 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1 + n2) n3 h3
  have h01 := l0L1Slice_concat (a := 0) (b := n0) (c := n1) (by omega) hB0 (by simpa using hB1)
  have h23 := l0L1Slice_concat (a := n0 + n1) (b := n2) (c := n3) (by omega) hB2 hB3
  have hAll := l0L1Slice_concat (a := 0) (b := n0 + n1) (c := n2 + n3) (by omega) h01 (by simpa using h23)
  unfold L0L1BlocksOk
  have hM : List.take (n0 + n1 + (n2 + n3)) (List.drop 0 cert.machCfg.blocks) = cert.machCfg.blocks := by
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  have hL : List.take (n0 + n1 + (n2 + n3)) (List.drop 0 cert.l1Fn.blocks) = cert.l1Fn.blocks := by
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hM, hL] at hAll
  exact hAll

theorem l0L1BlocksOk_of_6shards {cert : X86AtomCert} {lm : LeakModel}
    {n0 n1 n2 n3 n4 n5 : Nat}
    (hLenM : cert.machCfg.blocks.length = n0 + n1 + n2 + n3 + n4 + n5)
    (hLenL : cert.l1Fn.blocks.length = n0 + n1 + n2 + n3 + n4 + n5)
    (h0 : checkX86AtomCertShard cert lm 0 n0 = true)
    (h1 : checkX86AtomCertShard cert lm n0 n1 = true)
    (h2 : checkX86AtomCertShard cert lm (n0 + n1) n2 = true)
    (h3 : checkX86AtomCertShard cert lm (n0 + n1 + n2) n3 = true)
    (h4 : checkX86AtomCertShard cert lm (n0 + n1 + n2 + n3) n4 = true)
    (h5 : checkX86AtomCertShard cert lm (n0 + n1 + n2 + n3 + n4) n5 = true) :
    L0L1BlocksOk (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn := by
  have hB0 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn 0 n0 h0
  have hB1 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn n0 n1 h1
  have hB2 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1) n2 h2
  have hB3 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1 + n2) n3 h3
  have hB4 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1 + n2 + n3) n4 h4
  have hB5 := l0L1Slice_ok (x86AtomCheckData cert lm) cert.machCfg cert.l1Fn (n0 + n1 + n2 + n3 + n4) n5 h5
  have h01 := l0L1Slice_concat (a := 0) (b := n0) (c := n1) (by omega) hB0 (by simpa using hB1)
  have h012 := l0L1Slice_concat (a := 0) (b := n0 + n1) (c := n2) (by omega) h01 (by simpa using hB2)
  have h34 := l0L1Slice_concat (a := n0 + n1 + n2) (b := n3) (c := n4) (by omega) hB3 hB4
  have h345 := l0L1Slice_concat (a := n0 + n1 + n2) (b := n3 + n4) (c := n5) (by omega) h34
    (by simpa [Nat.add_assoc] using hB5)
  have hAll := l0L1Slice_concat (a := 0) (b := n0 + n1 + n2) (c := n3 + n4 + n5) (by omega) h012
    (by simpa [Nat.add_assoc] using h345)
  unfold L0L1BlocksOk
  have hM : List.take (n0 + n1 + n2 + (n3 + n4 + n5)) (List.drop 0 cert.machCfg.blocks) = cert.machCfg.blocks := by
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  have hL : List.take (n0 + n1 + n2 + (n3 + n4 + n5)) (List.drop 0 cert.l1Fn.blocks) = cert.l1Fn.blocks := by
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hM, hL] at hAll
  exact hAll

end

end VerifiedLibraries.MallocngX86
