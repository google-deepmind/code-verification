/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 -- proof-setup: allow-public-import
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3

/-!
# Kyber-1024 4-Lane `SampleNTT` Counter-Clamping & Loop-Exit Steppers (`KyberSampleClamp`)

Proves `rejClampEnc1_ok`, `rejClampEnc2_ok`, `rejClampDec1_ok`, and `rejClampDec2_ok` on
`subAtom 1006..1009`, discharging the 4 `csel` clamps (`clampSampled`) and the 4 counter exit
branches (`RejSlotClampedInv`), and exports `prove_clamp1`/`prove_clamp2` for `KyberKeyGen`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs SimdRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  clampSampled RejSlotRawInv RejSlotClampedInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  rejClampEnc1Atom rejClampEnc1Atom_len rejClampEnc1Atom_norel rejClampEnc1Atom_align
  rejClampEnc2Atom rejClampEnc2Atom_len rejClampEnc2Atom_norel rejClampEnc2Atom_align
  rejClampDec1Atom rejClampDec1Atom_len rejClampDec1Atom_norel rejClampDec1Atom_align
  rejClampDec2Atom rejClampDec2Atom_len rejClampDec2Atom_norel rejClampDec2Atom_align
  cnts4 rejSlotRawInv_sampled_le_271
  bv64_csel_clamp_decide
  bv64_lt256_iff_clamp bv64_not_lt256_iff_clamp
  bv64_hi255_iff_clamp bv64_not_hi255_iff_clamp
  bv64_le255_iff_clamp bv64_not_le255_iff_clamp
)

/-! ## 1. Subslice Entailments & Pure Condition Helpers -/

private theorem mk_clamp_sub {parent : CodeAtom} (seg : CodeAtom) {idx start len totalLen : Nat}
    (pl : LinkPlacement) (hlen : parent.bytes.length = totalLen) (hseg : seg = subAtom idx seg.bytes)
    (hbs : seg.bytes = (parent.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max parent.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : parent.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    CodeAtomLoaded parent pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 start)) := by
  rw [hseg]; exact codeAtomLoaded_subslice_noRelocs hlen hbs hlen4 hstart4 halign hbnd hrel

set_option maxRecDepth 2000 in
theorem rejClampEnc1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded rejClampEnc1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2904#64)) :=
  mk_clamp_sub rejClampEnc1Atom (idx := 1006) (start := 0x2904) (len := 0xb8)
    pl kyberEncapsNeonAtom_bytes_len rfl (by decide +kernel) (halign := rfl) (hrel := rfl)

set_option maxRecDepth 2000 in
theorem rejClampEnc2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded rejClampEnc2Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x36a4#64)) :=
  mk_clamp_sub rejClampEnc2Atom (idx := 1007) (start := 0x36a4) (len := 0xdc)
    pl kyberEncapsNeonAtom_bytes_len rfl (by decide +kernel) (halign := rfl) (hrel := rfl)

set_option maxRecDepth 2000 in
theorem rejClampDec1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded rejClampDec1Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x6274#64)) :=
  mk_clamp_sub rejClampDec1Atom (idx := 1008) (start := 0x6274) (len := 0xb8)
    pl kyberDecapsNeonAtom_bytes_len rfl (by decide +kernel) (halign := rfl) (hrel := rfl)

set_option maxRecDepth 2000 in
theorem rejClampDec2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded rejClampDec2Atom (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7014#64)) :=
  mk_clamp_sub rejClampDec2Atom (idx := 1009) (start := 0x7014) (len := 0xdc)
    pl kyberDecapsNeonAtom_bytes_len rfl (by decide +kernel) (halign := rfl) (hrel := rfl)

@[expose] def ClampKeepGpr (rb rb' : MachineRegs) : Prop :=
  rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp ∧ rb'.fpsr = rb.fpsr

macro "prove_clamp_gpr" : tactic => `(tactic|
  (unfold ClampKeepGpr;
   refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem cnts4_sp_eq (sp : BitVec 64) (off : Nat) (s0 s1 s2 s3 : Nat) :
    cnts4 (sp + BitVec.ofNat 64 off) s0 s1 s2 s3 =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 (BitVec.ofNat 64 s3))) := by
  unfold cnts4; simp only [AtomSep.atomAddr_add_off_add]

theorem decide_lt256_true {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 0x100#64) = true) : clampSampled s < 256 :=
  (bv64_lt256_iff_clamp hs).mp (of_decide_eq_true h)

theorem decide_lt256_false {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 0x100#64) = false) : clampSampled s = 256 :=
  (bv64_not_lt256_iff_clamp hs).mp (of_decide_eq_false h)

theorem decide_hi255_true {s : Nat} (hs : s ≤ 271)
    (h : decide (0xff#64 < BitVec.ofNat 64 s) = true) : clampSampled s = 256 :=
  (bv64_hi255_iff_clamp hs).mp (of_decide_eq_true h)

theorem decide_hi255_false {s : Nat} (hs : s ≤ 271)
    (h : decide (0xff#64 < BitVec.ofNat 64 s) = false) : clampSampled s < 256 :=
  (bv64_not_hi255_iff_clamp hs).mp (of_decide_eq_false h)

theorem decide_le255_true {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s ≤ 0xff#64) = true) : clampSampled s < 256 :=
  (bv64_le255_iff_clamp hs).mp (of_decide_eq_true h)

theorem decide_le255_false {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s ≤ 0xff#64) = false) : clampSampled s = 256 :=
  (bv64_not_le255_iff_clamp hs).mp (of_decide_eq_false h)

/-! ## 2. Parametric Counter-Clamp & Loop-Exit Proof Macros -/

macro "prove_clamp1 " atom:ident len:ident norel:ident align:ident
    cntOff:num spills:ident pl:ident sp:ident hsp16:ident
    hi0:ident hi1:ident hi2:ident hi3:ident rb:ident hrb_sp:ident hx:ident
    hcontDone:ident hcontMore:ident : tactic => `(tactic| (
  have hs0 := rejSlotRawInv_sampled_le_271 $hi0
  have hs1 := rejSlotRawInv_sampled_le_271 $hi1
  have hs2 := rejSlotRawInv_sampled_le_271 $hi2
  have hs3 := rejSlotRawInv_sampled_le_271 $hi3
  have hc0 := ($hi0).clamp; have hc1 := ($hi1).clamp; have hc2 := ($hi2).clamp; have hc3 := ($hi3).clamp
  rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  dsimp only at $hrb_sp $hx; cases ($hrb_sp).symm; subst $hx
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [← BitVec.add_zero (($pl).atomAddr ($atom).id), cnts4_sp_eq $sp $cntOff]
  unfold $spills; simp only [AtomSep.sepConj_assoc]
  sym_sample_seg $atom $len $norel $align $hsp16 to 0x68
  simp only [bv64_csel_clamp_decide hs0, bv64_csel_clamp_decide hs1,
    bv64_csel_clamp_decide hs2, bv64_csel_clamp_decide hs3]
  sym_branch hlo3
  · have hlt3 := decide_lt256_true hs3 (by assumption)
    sym_sample_seg $atom $len $norel $align $hsp16 to 0xa8; sym_branch hal
    refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
      ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
        (Or.inr (Or.inr (Or.inr hlt3))) hc0 hc1 hc2 hc3)
    rw [cnts4_sp_eq $sp $cntOff]; unfold $spills; sep_perm
  · have heq3 := decide_lt256_false hs3 (by assumption)
    sym_sample_seg $atom $len $norel $align $hsp16 to 0x74; sym_branch hlo2
    · have hlt2 := decide_lt256_true hs2 (by assumption)
      sym_sample_seg $atom $len $norel $align $hsp16 to 0xb8
      refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
        ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
          (Or.inr (Or.inr (Or.inl hlt2))) hc0 hc1 hc2 hc3)
      rw [cnts4_sp_eq $sp $cntOff]; unfold $spills; sep_perm
    · have heq2 := decide_lt256_false hs2 (by assumption)
      sym_sample_seg $atom $len $norel $align $hsp16 to 0x7c; sym_branch hlo1
      · have hlt1 := decide_lt256_true hs1 (by assumption)
        sym_sample_seg $atom $len $norel $align $hsp16 to 0xb8
        refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
          ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
            (Or.inr (Or.inl hlt1)) hc0 hc1 hc2 hc3)
        rw [cnts4_sp_eq $sp $cntOff]; unfold $spills; sep_perm
      · have heq1 := decide_lt256_false hs1 (by assumption)
        sym_sample_seg $atom $len $norel $align $hsp16 to 0x90; sym_branch hhi0
        · have heq0 := decide_hi255_true hs0 (by assumption)
          rw [heq0] at hc0 ⊢; rw [heq1] at hc1 ⊢; rw [heq2] at hc2 ⊢; rw [heq3] at hc3 ⊢
          refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
            ($hcontDone rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq $sp $cntOff]; unfold $spills; sep_perm
        · have hlt0 := decide_hi255_false hs0 (by assumption); sym_branch hal
          refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
            ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
              (Or.inl hlt0) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq $sp $cntOff]; unfold $spills; sep_perm))

macro "prove_clamp2 " atom:ident len:ident norel:ident align:ident
    cntOff:num writeU:ident written:ident readS:ident pl:ident sp:ident hsp16:ident
    hi0:ident hi1:ident hi2:ident hi3:ident rb:ident hrb_sp:ident hx:ident
    hcontDone:ident hcontMore:ident : tactic => `(tactic| (
  have hs0 := rejSlotRawInv_sampled_le_271 $hi0
  have hs1 := rejSlotRawInv_sampled_le_271 $hi1
  have hs2 := rejSlotRawInv_sampled_le_271 $hi2
  have hs3 := rejSlotRawInv_sampled_le_271 $hi3
  have hc0 := ($hi0).clamp; have hc1 := ($hi1).clamp; have hc2 := ($hi2).clamp; have hc3 := ($hi3).clamp
  rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩
  dsimp only at $hrb_sp $hx; cases ($hrb_sp).symm; subst $hx
  rcases sv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [← BitVec.add_zero (($pl).atomAddr ($atom).id), cnts4_sp_eq $sp $cntOff]
  unfold $writeU $readS; simp only [AtomSep.sepConj_assoc]
  sym_sample_seg $atom $len $norel $align $hsp16 to 0xc0
  simp only [bv64_csel_clamp_decide hs0, bv64_csel_clamp_decide hs1,
    bv64_csel_clamp_decide hs2, bv64_csel_clamp_decide hs3]
  sym_branch hlo3
  · have hlt3 := decide_lt256_true hs3 (by assumption)
    refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
      ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
        (Or.inr (Or.inr (Or.inr hlt3))) hc0 hc1 hc2 hc3)
    rw [cnts4_sp_eq $sp $cntOff]; unfold $written $readS; dsimp only; sep_perm
  · have heq3 := decide_lt256_false hs3 (by assumption)
    sym_sample_seg $atom $len $norel $align $hsp16 to 0xc8; sym_branch hlo2
    · have hlt2 := decide_lt256_true hs2 (by assumption)
      refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
        ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
          (Or.inr (Or.inr (Or.inl hlt2))) hc0 hc1 hc2 hc3)
      rw [cnts4_sp_eq $sp $cntOff]; unfold $written $readS; dsimp only; sep_perm
    · have heq2 := decide_lt256_false hs2 (by assumption)
      sym_sample_seg $atom $len $norel $align $hsp16 to 0xd0; sym_branch hlo1
      · have hlt1 := decide_lt256_true hs1 (by assumption)
        refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
          ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
            (Or.inr (Or.inl hlt1)) hc0 hc1 hc2 hc3)
        rw [cnts4_sp_eq $sp $cntOff]; unfold $written $readS; dsimp only; sep_perm
      · have heq1 := decide_lt256_false hs1 (by assumption)
        sym_sample_seg $atom $len $norel $align $hsp16 to 0xd8; sym_branch hls0
        · have hlt0 := decide_le255_true hs0 (by assumption)
          refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
            ($hcontMore rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl)
              (Or.inl hlt0) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq $sp $cntOff]; unfold $written $readS; dsimp only; sep_perm
        · have heq0 := decide_le255_false hs0 (by assumption)
          rw [heq0] at hc0 ⊢; rw [heq1] at hc1 ⊢; rw [heq2] at hc2 ⊢; rw [heq3] at hc3 ⊢
          refine bind_regs_code fun rb' hrb' => AtomSep.Reaches.mono_pre ?_
            ($hcontDone rb' (by rw [hrb']; prove_clamp_gpr) (by rw [hrb']; rfl) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq $sp $cntOff]; unfold $written $readS; dsimp only; sep_perm))

/-! ## 3. SIMD Register & Stack Spill Bundles -/

@[expose] def clamp1Simd (sv : SimdRegs)
    (w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128) : SimdRegs :=
  { sv with
    v3 := w3, v4 := w4, v6 := w6, v7 := w7, v9 := w9, v11 := w11,
    v13 := w13, v14 := w14, v22 := w22, v23 := w23, v25 := w25, v29 := w29, v31 := w31 }

@[expose] def clamp1SpillsEnc (sp : BitVec 64)
    (w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x4b0#64) .full (leBytes128 w4) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 w25) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 w9) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 w31) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 w6) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 w11) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x960#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x9a0#64) .full (leBytes128 w3)

@[expose] def clamp1SpillsDec (sp : BitVec 64)
    (w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x4f0#64) .full (leBytes128 w4) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 w25) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 w9) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 w31) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 w6) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x970#64) .full (leBytes128 w11) ∗
  ptsTo (sp + 0x980#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x9b0#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x9f0#64) .full (leBytes128 w3)

@[expose] def clamp2Simd (sv : SimdRegs)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) :
    SimdRegs :=
  { sv with
    v0 := w0, v1 := w1, v3 := w3, v4 := w4, v5 := w5, v6 := w6, v7 := w7, v8 := w8, v9 := w9,
    v11 := sv.v7, v13 := w13, v14 := w14, v15 := w15, v16 := w16, v17 := w17,
    v21 := sv.v19, v22 := w22, v23 := w23, v25 := w25, v26 := w26, v28 := w28, v29 := w29,
    v31 := sv.v23 }

@[expose] def clamp2ReadEnc (sp : BitVec 64)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) :
    SepProp :=
  ptsTo (sp + 0x470#64) .full (leBytes128 w5) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 w1) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 w17) ∗ ptsTo (sp + 0x4b0#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x4c0#64) .full (leBytes128 w25) ∗ ptsTo (sp + 0x4d0#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 w16) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 w26) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 w28) ∗ ptsTo (sp + 0x820#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 w8) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 w0) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x960#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x990#64) .full (leBytes128 w15) ∗ ptsTo (sp + 0x9a0#64) .full (leBytes128 w3)

@[expose] def clamp2WriteUninitEnc (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x4a0#64) 16 ∗ ptsToUninit (sp + 0x710#64) 16 ∗
  ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x7c0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗
  ptsToUninit (sp + 0x810#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

@[expose] def clamp2WrittenEnc (sp : BitVec 64) (sv : SimdRegs) : SepProp :=
  ptsTo (sp + 0x4a0#64) .full (leBytes128 sv.v21) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 sv.v17) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 sv.v1) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 sv.v26) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 sv.v4) ∗ ptsTo (sp + 0x7f0#64) .full (leBytes128 sv.v27) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 sv.v10) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 sv.v31)

@[expose] def clamp2ReadDec (sp : BitVec 64)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) :
    SepProp :=
  ptsTo (sp + 0x4b0#64) .full (leBytes128 w5) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 w1) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 w17) ∗ ptsTo (sp + 0x4f0#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x500#64) .full (leBytes128 w25) ∗ ptsTo (sp + 0x510#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 w16) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 w26) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 w28) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 w8) ∗ ptsTo (sp + 0x8f0#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 w0) ∗
  ptsTo (sp + 0x980#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x9b0#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x9e0#64) .full (leBytes128 w15) ∗ ptsTo (sp + 0x9f0#64) .full (leBytes128 w3)

@[expose] def clamp2WriteUninitDec (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x4e0#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7e0#64) 16 ∗
  ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16

@[expose] def clamp2WrittenDec (sp : BitVec 64) (sv : SimdRegs) : SepProp :=
  ptsTo (sp + 0x4e0#64) .full (leBytes128 sv.v21) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 sv.v17) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 sv.v1) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 sv.v26) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 sv.v4) ∗ ptsTo (sp + 0x830#64) .full (leBytes128 sv.v27) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 sv.v10) ∗ ptsTo (sp + 0x990#64) .full (leBytes128 sv.v31)

/-! ## 4. Encaps & Decaps Clamping Steppers -/

theorem rejClampEnc1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx25 : rb.x25 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr rejClampEnc1Atom.id + 0xe7c#64)
        (CodeAtomLoaded rejClampEnc1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
          clamp1SpillsEnc sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr rejClampEnc1Atom.id + 0xb8#64)
        (CodeAtomLoaded rejClampEnc1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x60c0#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗
          clamp1SpillsEnc sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejClampEnc1Atom.id)
      (CodeAtomLoaded rejClampEnc1Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x60c0#64) s0 s1 s2 s3 ∗
        clamp1SpillsEnc sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post := by
  prove_clamp1 rejClampEnc1Atom rejClampEnc1Atom_len rejClampEnc1Atom_norel rejClampEnc1Atom_align
    0x60c0 clamp1SpillsEnc pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx25 hcontDone hcontMore

theorem rejClampEnc2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx25 : rb.x25 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr rejClampEnc2Atom.id + 0xdc#64)
        (CodeAtomLoaded rejClampEnc2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗ clamp2WrittenEnc sp rb.simd ∗
          clamp2ReadEnc sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr rejClampEnc2Atom.id - 0xce8#64)
        (CodeAtomLoaded rejClampEnc2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x60c0#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗ clamp2WrittenEnc sp rb.simd ∗
          clamp2ReadEnc sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejClampEnc2Atom.id)
      (CodeAtomLoaded rejClampEnc2Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x60c0#64) s0 s1 s2 s3 ∗ clamp2WriteUninitEnc sp ∗
        clamp2ReadEnc sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post := by
  prove_clamp2 rejClampEnc2Atom rejClampEnc2Atom_len rejClampEnc2Atom_norel rejClampEnc2Atom_align
    0x60c0 clamp2WriteUninitEnc clamp2WrittenEnc clamp2ReadEnc pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx25
    hcontDone hcontMore

theorem rejClampDec1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx25 : rb.x25 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr rejClampDec1Atom.id + 0xe7c#64)
        (CodeAtomLoaded rejClampDec1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
          clamp1SpillsDec sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp1Simd rb.simd w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr rejClampDec1Atom.id + 0xb8#64)
        (CodeAtomLoaded rejClampDec1Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x6750#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗
          clamp1SpillsDec sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejClampDec1Atom.id)
      (CodeAtomLoaded rejClampDec1Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x6750#64) s0 s1 s2 s3 ∗
        clamp1SpillsDec sp w3 w4 w6 w7 w9 w11 w13 w14 w22 w23 w25 w29 w31 ∗ R) post := by
  prove_clamp1 rejClampDec1Atom rejClampDec1Atom_len rejClampDec1Atom_norel rejClampDec1Atom_align
    0x6750 clamp1SpillsDec pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx25 hcontDone hcontMore

theorem rejClampDec2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx25 : rb.x25 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr rejClampDec2Atom.id + 0xdc#64)
        (CodeAtomLoaded rejClampDec2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x6750#64) 256 256 256 256 ∗ clamp2WrittenDec sp rb.simd ∗
          clamp2ReadDec sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr rejClampDec2Atom.id - 0xce8#64)
        (CodeAtomLoaded rejClampDec2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x6750#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗ clamp2WrittenDec sp rb.simd ∗
          clamp2ReadDec sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post) :
    Reaches onExit (pl.atomAddr rejClampDec2Atom.id)
      (CodeAtomLoaded rejClampDec2Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x6750#64) s0 s1 s2 s3 ∗ clamp2WriteUninitDec sp ∗
        clamp2ReadDec sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post := by
  prove_clamp2 rejClampDec2Atom rejClampDec2Atom_len rejClampDec2Atom_norel rejClampDec2Atom_align
    0x6750 clamp2WriteUninitDec clamp2WrittenDec clamp2ReadDec pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx25
    hcontDone hcontMore

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
