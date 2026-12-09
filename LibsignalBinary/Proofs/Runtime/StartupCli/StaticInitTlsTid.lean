/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.InitTpTid
import LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid

/-!
# `static_init_tls` (`__init_tls`) Proof Persisting `td->tid` (`StartupCli.StaticInitTlsTid`)

Verifies `init_tlsAtom` (`static_init_tls(aux)` / `__init_tls(aux)`, `stackNeed := 96`) against
`staticInitTlsTidSpec`, threading `ptsToU32 (tp - 0xa8#64) .discarded 1#32` (`td->tid = 1#32`) from
`InitTpTid.init_tp_with_tid_sym_ok` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails AbiCallOk Reaches MachineRegs StackBelow ptsTo
  tpidrOwn regsOwn pers_dup sepConj_mono ptsTo_split_slice word32OfBytesLE_leBytes32
  word64OfBytesLE_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen BssDataAtomInit)
open VerifiedLibraries.MuslRust (init_tlsAtom copy_tlsAtom init_tpAtom set_thread_areaAtom
  main_tlsAtom builtin_tlsAtom default_stacksizeAtom libcAtom sysinfoAtom
  copyTlsRustSpec copy_tls_sym_ok memcpySpec)
open VerifiedLibraries.MuslRust.Pure (builtinTlsBytes)
open VerifiedLibraries.MuslRust.StaticInitTlsInternal (ofNat64_succ_sub_one ofNat64_succ_ne_zero
  readSlice8_eq_leBytes64_word64 readSlice4_curPhdr_eq_leBytes32 readSlice8_curPhdr_eq_leBytes64
  recombine_phdr_slice StaticTlsFramePreserved framePreserved_of_mk with_cur_regs
  with_cur_regs_ptsTo)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (initTpTidSpec staticInitTlsTidSpec)
open LibsignalBinary.Proofs.Runtime.StartupCli.InitTpTid (init_tp_with_tid_sym_ok)
open LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTailTid (static_init_tls_tid_at_0xb0)

/-! ## 1. Program-Header Scan Loop (`+0x3c .. +0xac`, Top-Tested at `+0x60`) -/

private theorem phdr_scan_latch_at_0x54
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx R : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs) (phdrAddr phnum : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzCur : List (BitVec 8)) (rem' idx : Nat) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (haux_len : 48 ≤ auxBytes.length) (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hsum : idx + (rem' + 1) = phnum.toNat) (hf : StaticTlsFramePreserved rb0 rb)
    (hx0 : rb.x0 = rb0.x0) (hx1 : rb.x1 = phdrAddr + BitVec.ofNat 64 (56 * idx))
    (hx3 : rb.x3 = 0#64) (hx4 : rb.x4 = BitVec.ofNat 64 (rem' + 1)) (hx5 : rb.x5 = 0#64)
    (hx6 : rb.x6 = if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64)
    (hx7 : rb.x7 = pl.symAddr "__default_stacksize") (hx9 : rb.x9 = phdrAddr)
    (hx10 : rb.x10 = 0x6474e551#64) (hx11 : rb.x11 = 0x800000#64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (ih : ∀ (rb' : MachineRegs) (stackSz' : List (BitVec 8)),
      StaticTlsFramePreserved rb0 rb' → rb'.x0 = rb0.x0 →
      rb'.x1 = phdrAddr + BitVec.ofNat 64 (56 * (idx + 1)) → rb'.x3 = 0#64 →
      rb'.x4 = BitVec.ofNat 64 rem' → rb'.x5 = 0#64 →
      rb'.x6 = (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) →
      rb'.x7 = pl.symAddr "__default_stacksize" → rb'.x9 = phdrAddr →
      rb'.x10 = 0x6474e551#64 → rb'.x11 = 0x800000#64 →
      stackSz'.length = default_stacksizeAtom.size →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗ R) post) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x54#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq
            (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq
            (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  have _ := hcode
  rw [recombine_phdr_slice phdrAddr phdrDq phdrBytes (56 * idx) (by omega) (by omega)]
  have hregs : regsOwn rb =
      regsOwn { rb with x0 := rb0.x0, x1 := phdrAddr + BitVec.ofNat 64 (56 * idx),
                        x4 := BitVec.ofNat 64 (rem' + 1) } := by rw [← hx0, ← hx1, ← hx4]
  rw [hregs]; sym_steps 1
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x20) (by omega),
      word64OfBytesLE_leBytes64, haux32]
  sym_steps 2; apply with_cur_regs; intro rb_next
  refine Reaches.mono_pre ?_
    (ih rb_next stackSzCur (framePreserved_of_mk hf) rfl
      (by dsimp only [rb_next]; exact congrArg (phdrAddr + BitVec.ofNat 64 ·) (by omega))
      hx3 (ofNat64_succ_sub_one rem') hx5 hx6 hx7 hx9 hx10 hx11 hstack_len)
  sep_cancel

private theorem phdr_scan_at_0x88
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx R : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs) (phdrAddr phnum : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzCur : List (BitVec 8)) (rem' idx : Nat) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (haux_len : 48 ≤ auxBytes.length) (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hsum : idx + (rem' + 1) = phnum.toNat) (hf : StaticTlsFramePreserved rb0 rb)
    (hx0 : rb.x0 = rb0.x0) (hx1 : rb.x1 = phdrAddr + BitVec.ofNat 64 (56 * idx))
    (hx3 : rb.x3 = 0#64) (hx4 : rb.x4 = BitVec.ofNat 64 (rem' + 1)) (hx5 : rb.x5 = 0#64)
    (hx6 : rb.x6 = if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64)
    (hx7 : rb.x7 = pl.symAddr "__default_stacksize") (hx9 : rb.x9 = phdrAddr)
    (hx10 : rb.x10 = 0x6474e551#64) (hx11 : rb.x11 = 0x800000#64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (ih : ∀ (rb' : MachineRegs) (stackSz' : List (BitVec 8)),
      StaticTlsFramePreserved rb0 rb' → rb'.x0 = rb0.x0 →
      rb'.x1 = phdrAddr + BitVec.ofNat 64 (56 * (idx + 1)) → rb'.x3 = 0#64 →
      rb'.x4 = BitVec.ofNat 64 rem' → rb'.x5 = 0#64 →
      rb'.x6 = (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) →
      rb'.x7 = pl.symAddr "__default_stacksize" → rb'.x9 = phdrAddr →
      rb'.x10 = 0x6474e551#64 → rb'.x11 = 0x800000#64 →
      stackSz'.length = default_stacksizeAtom.size →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗ R) post) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x88#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq
            (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq
            (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  have _ := hcode
  have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hstack_len4 : stackSzCur.length = 4 := hstack_len
  generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx1 ⊢
  have hregs : regsOwn rb =
      regsOwn { rb with x1 := curPhdr, x7 := pl.symAddr "__default_stacksize",
                        x10 := 0x6474e551#64, x11 := 0x800000#64 } := by
    rw [← hx1, ← hx7, ← hx10, ← hx11]
  rw [hregs]; sym_steps 1; sym_branch hb_gnu
  · subst hcur_eq; apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
        auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
        hcode haux_len haux32 hphdr_len hphdr_bound hsum
        (framePreserved_of_mk hf) hx0 rfl hx3 hx4 hx5 hx6 rfl hx9 rfl rfl hstack_len ih)
    sep_cancel
  · sym_steps 3; sym_branch hb_ls
    · subst hcur_eq; apply with_cur_regs; intro rb_next
      refine Reaches.mono_pre ?_
        (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
          auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
          hcode haux_len haux32 hphdr_len hphdr_bound hsum
          (framePreserved_of_mk hf) hx0 rfl hx3 hx4 hx5 hx6 rfl hx9 rfl rfl hstack_len ih)
      sep_cancel
    · sym_steps 4; subst hcur_eq
      apply with_cur_regs_ptsTo; intro rb_next stackSzNext
      refine Reaches.mono_pre ?_
        (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
          auxDq auxBytes phdrDq phdrBytes stackSzNext rem' idx post
          hcode haux_len haux32 hphdr_len hphdr_bound hsum
          (framePreserved_of_mk hf) hx0 rfl hx3 hx4 hx5 hx6 rfl hx9 rfl rfl rfl ih)
      sep_cancel

private theorem phdr_scan_loop_at_0x60
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx R : SepProp) [SepPersistent ctx]
    (rb0 : MachineRegs) (phdrAddr phnum : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8)) (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (haux_len : 48 ≤ auxBytes.length) (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (hcont : ∀ (rb_b0 : MachineRegs) (stackSzCur : List (BitVec 8)),
      StaticTlsFramePreserved rb0 rb_b0 →
      rb_b0.x3 = 0#64 → rb_b0.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) →
      stackSzCur.length = default_stacksizeAtom.size →
      Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xb0#64)
        (ctx ∗ regsOwn rb_b0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post) :
    ∀ (rem idx : Nat), idx + rem = phnum.toNat →
      ∀ (rb : MachineRegs) (stackSzCur : List (BitVec 8)),
        StaticTlsFramePreserved rb0 rb → rb.x0 = rb0.x0 →
        rb.x1 = phdrAddr + BitVec.ofNat 64 (56 * idx) → rb.x3 = 0#64 →
        rb.x4 = BitVec.ofNat 64 rem → rb.x5 = 0#64 →
        rb.x6 = (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) →
        rb.x7 = pl.symAddr "__default_stacksize" → rb.x9 = phdrAddr →
        rb.x10 = 0x6474e551#64 → rb.x11 = 0x800000#64 →
        stackSzCur.length = default_stacksizeAtom.size →
        Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x60#64)
          (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro idx hsum rb stackSzCur hf _ _ hx3 hx4 _ hx6 _ _ _ _ hstack_len
    have _ := hcode
    have hx6_tls : rb.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) := by
      rw [hx6]; split <;> first | rfl | omega
    have hregs : regsOwn rb = regsOwn { rb with x4 := 0#64 } := by rw [← hx4]
    rw [hregs]; sym_steps 1; apply with_cur_regs; intro rb_next
    exact Reaches.mono_pre (by sep_cancel)
      (hcont rb_next stackSzCur (framePreserved_of_mk hf) hx3 hx6_tls hstack_len)
  | succ rem' ih =>
    intro idx hsum rb stackSzCur hf hx0 hx1 hx3 hx4 hx5 hx6 hx7 hx9 hx10 hx11 hstack_len
    have _ := hcode
    have hphnum_lt : phnum.toNat < 2 ^ 64 := phnum.isLt
    have hrem_ne : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := ofNat64_succ_ne_zero (by omega)
    have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 :=
      AtomSep.Pure.readSlice_length (by omega)
    have ih_step := ih (idx + 1) (by omega)
    have hx6_keep (hne : idx ≠ tlsIdx) :
        (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) =
          (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64) := by
      split <;> split <;> first | rfl | omega
    rw [ptsTo_split_slice (base := phdrAddr) (dq := phdrDq) (fullBs := phdrBytes)
        (off := 56 * idx) (width := 56) (by omega) (by omega)]
    generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx1 ⊢
    have hregs : regsOwn rb =
        regsOwn { rb with x1 := curPhdr, x4 := BitVec.ofNat 64 (rem' + 1),
                          x5 := 0#64, x9 := phdrAddr } := by
      rw [← hx1, ← hx4, ← hx5, ← hx9]
    rw [hregs]; sym_branch hcbz4
    · exfalso; rw [beq_iff_eq] at hcbz4; exact hrem_ne hcbz4
    · sym_steps 2
      rw [readSlice4_curPhdr_eq_leBytes32 (bs := phdrBytes) (off := 56 * idx) (by omega),
          word32OfBytesLE_leBytes32]
      sym_branch hb6
      · have hp6 : word32OfBytesLE phdrBytes (56 * idx) = 6#32 := beq_iff_eq.mp hb6
        have hv6 := hphdr6 idx (by omega) hp6
        have hne_tls : idx ≠ tlsIdx := by
          intro heq; have hp7 := (htls_iff idx (by omega)).mpr heq; rw [hp6] at hp7; cases hp7
        sym_steps 1
        rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * idx) (sub := 0x10)
            (by decide) (by omega), word64OfBytesLE_leBytes64, hv6]
        sym_steps 2; subst hcur_eq; apply with_cur_regs; intro rb_next
        refine Reaches.mono_pre ?_
          (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
            auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
            hcode haux_len haux32 hphdr_len hphdr_bound hsum
            (framePreserved_of_mk hf) hx0 rfl rfl rfl rfl
            (by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls])
            hx7 rfl hx10 hx11 hstack_len ih_step)
        sep_cancel
      · sym_steps 1; sym_branch hb2
        · sym_steps 1; sym_branch hb7
          · have hne7 : word32OfBytesLE phdrBytes (56 * idx) ≠ 7#32 := bne_iff_ne.mp hb7
            have hne_tls : idx ≠ tlsIdx := mt (htls_iff idx (by omega)).mpr hne7
            subst hcur_eq; apply with_cur_regs; intro rb_next
            refine Reaches.mono_pre ?_
              (phdr_scan_at_0x88 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
                auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
                hcode haux_len haux32 hphdr_len hphdr_bound hsum
                (framePreserved_of_mk hf) hx0 rfl hx3 rfl rfl
                (by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls])
                hx7 rfl hx10 hx11 hstack_len ih_step)
            sep_cancel
          · have hp7 : word32OfBytesLE phdrBytes (56 * idx) = 7#32 := bne_eq_false_iff_eq.mp hb7
            have heq_tls : idx = tlsIdx := (htls_iff idx (by omega)).mp hp7
            sym_steps 1; subst hcur_eq; apply with_cur_regs; intro rb_next
            refine Reaches.mono_pre ?_
              (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
                auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
                hcode haux_len haux32 hphdr_len hphdr_bound hsum
                (framePreserved_of_mk hf) hx0 rfl hx3 rfl rfl
                (by dsimp only [rb_next]; rw [heq_tls]; split <;> first | rfl | omega)
                hx7 rfl hx10 hx11 hstack_len ih_step)
            sep_cancel
        · have hp2 : word32OfBytesLE phdrBytes (56 * idx) = 2#32 := bne_eq_false_iff_eq.mp hb2
          have hne_tls : idx ≠ tlsIdx := by
            intro heq; have hp7 := (htls_iff idx (by omega)).mpr heq; rw [hp2] at hp7; cases hp7
          sym_steps 1; subst hcur_eq; apply with_cur_regs; intro rb_next
          refine Reaches.mono_pre ?_
            (phdr_scan_latch_at_0x54 onExit pl ctx R rb0 rb_next phdrAddr phnum tlsIdx
              auxDq auxBytes phdrDq phdrBytes stackSzCur rem' idx post
              hcode haux_len haux32 hphdr_len hphdr_bound hsum
              (framePreserved_of_mk hf) hx0 rfl hx3 rfl rfl
              (by dsimp only [rb_next]; rw [hx6, hx6_keep hne_tls])
              hx7 rfl hx10 hx11 hstack_len ih_step)
          sep_cancel

/-! ## 2. Top-Level `static_init_tls` (`__init_tls`) Theorems -/

theorem static_init_tls_tid_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpTidSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  have _ := hcode; have _ := hgot
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0; dsimp only [staticInitTlsTidSpec]
  apply Reaches.assert_pure
    (φ := 48 ≤ auxBytes.length ∧ rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧ word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧ 0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧ phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧ tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧ tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧ pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧ sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨haux_len, _, haux24, haux32, haux40, hphdr_pos, hphdr_len, hphdr_bound, htls_lt,
    hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
    htdata_align, htdata_bound, htdata_len, hdyn_zero, hmain_ne, hbuiltin_bound,
    hstack_len, hlibc_len, hsys_len⟩
  have hf0 : StaticTlsFramePreserved rb0 { rb0 with sp := rb0.sp - 16#64 } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_stack_alloc 16
  sym_steps 5
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x18) (by omega),
      word64OfBytesLE_leBytes64, haux24]
  sym_steps 3
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps 6
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 0x28) (by omega),
      word64OfBytesLE_leBytes64, haux40]
  sym_steps 1
  apply with_cur_regs; intro rb_next
  refine Reaches.mono_pre ?_
    (phdr_scan_loop_at_0x60 onExit pl ctx
      (StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      rb0 phdrAddr phnum tlsIdx auxDq auxBytes phdrDq phdrBytes _
      hcode haux_len haux32 hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
      (fun rb_b0 stackSzCur hf_b0 hx3_b0 hx6_b0 hsz_b0 =>
        Reaches.mono_pre (by sep_cancel)
          (static_init_tls_tid_at_0xb0 onExit pl ctx rb0 rb_b0
            oldTp phdrAddr phnum tdataVaddr tlsIdx
            auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
            stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
            hcode hcopy hinit_tp hsp0 hsp_bound hf_b0 hx3_b0 hx6_b0
            hphdr_pos hphdr_len hphdr_bound htls_lt
            htls_vaddr htls_filesz htls_memsz htls_align
            htdata_align htdata_bound htdata_len hmain_ne hbuiltin_bound
            hsz_b0 hlibc_len hsys_len))
      phnum.toNat 0 (Nat.zero_add phnum.toNat) rb_next stackSzBs
      (framePreserved_of_mk hf0) rfl
      (by dsimp only [rb_next]; exact (BitVec.add_zero phdrAddr).symm)
      rfl
      (by dsimp only [rb_next]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      (by dsimp only [rb_next]; exact hdyn_zero)
      rfl rfl rfl rfl rfl hstack_len)
  sep_cancel

theorem init_tls_with_tid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsTidSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_tid_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_with_tid_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

end LibsignalBinary.Proofs.Runtime.StartupCli.StaticInitTlsTid
