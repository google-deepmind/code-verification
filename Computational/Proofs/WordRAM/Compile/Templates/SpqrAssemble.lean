/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.Templates.Varint -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Shared `DetTAt`/`DetBT4` Engine, `detT_*` Tactics & `spqrAssembleMsg` Finisher (`spqrFin`)

Untrusted. Provides:
* **§0.** Touched-tracking WP continuation engine (`DetT`, `DetTB`, `DetTAt`), `detT_*` proof
  automation tactics, and reusable `DetBT4` upgrades of `rdCode`, `setupCode`, `finCode`,
  `copyLoop`, `tailCode`, `litCode`, and `shape`.
* **§1–3.** `spqrFin w dst o` (111 instructions, `64 ≤ w`), verified via unified `spqr_detTB`.
* **§4.** Shared `O(n)` simplifying Word-RAM symbolic executor (`symExecC`, `csym_run`,
  `detTAt_csym*`, `sTB*`, `iteStep`, `upd_fast`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits wordsFor)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree det_of det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow execs_touchedBelow BlockExitsTouched blockExitsTouched_of_det touchedBelow_of_det)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_one_lt
  shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb memW
  memW_other sb_memW_lt sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode copyLoop rd_detBT4 copyLoop_detBT4)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  fl_take wordsFor_eq setupCode finCode tailCode setupCode_length SegSt setup_det fin_det seg_loop tail_det)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg litCode shape ProPre ProPost
  PassSt TailPost lit_det)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl blob_facts gD_app_l gD_app_r)
open Computational.Proofs.WordRAM.Compile.Templates.AppendLoop (gD_take)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vB div_pow_succ vbyte_succ
  vbyte_lt frame_lt frame_testBit_succ wrCode_detBT4)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (blkSplit loopParts detStraightLen
  detSeqEx detWhileEx DetAt detAt_intro detAt_reidx detAt_mono detAt_rawIte_true detAt_rawIte_false
  detAt_loop_done detAt_loop_step)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Ite (detAt_ite_true)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex maxField maxFields
  detBT4_of_detB detBT4_of_detB_touched detBT4_seq blockAt_split)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (execs_noStore
  execs_avoidRegs execs_avoidReg execs_onlyWrites SymExpr SymMem SymRegs SymState
  SafeAllObls TouchAllObls safeAllObls_iff touchAllObls_iff)

export Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (iteCode iteCode_length)

/-! ## 0. Shared `DetTAt` Continuation Engine, `detT_*` Tactics & Core `DetBT4` Primitives -/

section DetTAtLib

@[expose] def isNoMemInstr {r : Nat} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ => true
  | _ => false

@[expose] def isNoMemAll {r : Nat} : List (RAMInstr r) → Bool
  | [] => true
  | i :: rest => isNoMemInstr i && isNoMemAll rest

theorem noMemAll_touchedBelow {r : Nat} (B : Nat) :
    ∀ {is : List (RAMInstr r)} (_ : isNoMemAll is = true) (c : RAMCfg r), InstrsTouchedBelow B is c
  | [], _, _ => trivial
  | i :: rest, h, c => by
    simp only [isNoMemAll, Bool.and_eq_true] at h
    refine ⟨?_, noMemAll_touchedBelow B h.2 (exec i c)⟩
    cases i <;> simp [isNoMemInstr, InstrTouchedBelow] at h ⊢

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

abbrev DetTAt (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (o L : Nat)
    (c : RAMCfg numRegs) (Post : RAMCfg numRegs → Prop) (T B : Nat) : Prop :=
  DetAt (spec := spec) w M p o L c (fun c' => Post c' ∧ TouchedBelow B c c') T

abbrev DetT (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (o L : Nat)
    (Pre : RAMCfg numRegs → Prop) (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (T : Nat) (B : RAMCfg numRegs → Nat) : Prop :=
  DetB (spec := spec) w M p o L Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') T

abbrev DetTB (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (o L : Nat)
    (Pre : RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (T : Nat) (B : RAMCfg numRegs → Nat) : Prop :=
  ∃ g, DetT (spec := spec) w M p o L Pre g Q T B

theorem detTAt_intro {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : ∀ c, Pre c → DetTAt (spec := spec) w M p o L c (Q c) T (B c)) :
    DetTB (spec := spec) w M p o L Pre Q T B := detAt_intro h

theorem detTB_toDetB {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetTB (spec := spec) w M p o L Pre Q T B) :
    ∃ g, DetB (spec := spec) w M p o L Pre g Q T :=
  let ⟨g, hg⟩ := h; ⟨g, hg.mono' (fun _ hp => hp) (fun _ _ _ hq => hq.1) le_rfl⟩

theorem detTB_toBlockExitsTouched {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetTB (spec := spec) w M p o L Pre Q T B) :
    BlockExitsTouched (spec := spec) w M p o L Pre B :=
  let ⟨_, hg⟩ := h; blockExitsTouched_of_det hg (fun _ hpc hc => (hg.facts hpc hc).2.1.2)

theorem detBT4Ex_of_detTAt {o N T : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (hb : BlockAt p o blk) (hS : SmallP N blk) (hQ : QFree blk)
    (h : ∀ c, Pre c → DetTAt (spec := spec) w M p o blk.length c (Q c) T (B c)) :
    DetBT4Ex (spec := spec) w M p o blk N Pre Q T B :=
  let ⟨g, hg⟩ := detAt_intro h; ⟨g, ⟨hb, hg, hS, hQ⟩⟩

theorem detT_straight_mk {o L : Nat} {code : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} (hb : BlockAt p o code) (hL : code.length = L)
    (hsafe : ∀ c, Pre c → SafeAll w code c) (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) code c)
    (hPost : ∀ c, Pre c → Q c (execs code c)) :
    DetT (spec := spec) w M p o L Pre (execs code) Q L B :=
  (detStraightLen code o L hb hL).mono' hsafe
    (fun c _ hc _ => ⟨hPost c hc, execs_touchedBelow (htch c hc)⟩) le_rfl

theorem detTAt_done {o T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hPost : Post c) : DetTAt (spec := spec) w M p o 0 c Post T B :=
  ⟨execs [], (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
    (fun _ h => nomatch h)).mono' (fun _ _ => trivial)
    (fun _ _ hsc _ => by subst hsc; exact ⟨hPost, TouchedBelow.refl B _⟩) (Nat.zero_le _)⟩

theorem detTAt_mono {o L L' T T' B B' : Nat} {c : RAMCfg numRegs}
    {Post Post' : RAMCfg numRegs → Prop} (h : DetTAt (spec := spec) w M p o L c Post T B)
    (hPost : ∀ c', Post c' → Post' c') (hL : L = L' := by omega) (hT : T ≤ T' := by omega)
    (hB : B ≤ B' := by omega) : DetTAt (spec := spec) w M p o L' c Post' T' B' :=
  detAt_mono h (fun _ ⟨hp, ht⟩ => ⟨hPost _ hp, ht.mono hB⟩) hL hT

theorem detTAt_reidx {o o' L L' T T' B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (h : DetTAt (spec := spec) w M p o' L' c Post T' B) (ho : o = o' := by omega)
    (hL : L = L' := by omega) (hT : T' ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := detAt_reidx h ho hL hT

theorem detTAt_seq {o la L tA T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (h : DetTAt (spec := spec) w M p o la c
      (fun c1 => DetTAt (spec := spec) w M p (o + la) (L - la) c1 Post (T - tA) B) tA B)
    (hla : la ≤ L := by omega) (htA : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detSeqEx h (detAt_intro (Pre := fun c1 =>
    DetTAt (spec := spec) w M p (o + la) (L - la) c1 Post (T - tA) B ∧ TouchedBelow B c c1)
    fun _ ⟨hc1, ht1⟩ => detAt_mono hc1 (fun _ ⟨hp, ht2⟩ => ⟨hp, ht1.trans ht2⟩) rfl le_rfl)
    rfl (by omega) (by omega)

theorem detTAt_straight {o o1 la L T B : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c) (htch : InstrsTouchedBelow B code c)
    (hCont : DetTAt (spec := spec) w M p (o1 + la) (L - la) (execs code c) Post (T - la) B)
    (hla : code.length = la := by first | rfl | (simp; try omega)) (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho
  have h1 : DetTAt (spec := spec) w M p o1 la c (fun c1 => c1 = execs code c) la B :=
    ⟨execs code, (detStraightLen code o1 la hb hla).mono' (fun _ hsc => hsc ▸ hsafe)
      (fun _ _ hsc _ => by subst hsc; exact ⟨rfl, execs_touchedBelow htch⟩) le_rfl⟩
  exact detTAt_seq (detTAt_mono h1 (fun _ heq => heq ▸ hCont) rfl le_rfl le_rfl) hL hT

theorem detTAt_straight_end {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c) (htch : InstrsTouchedBelow B code c) (hPost : Post (execs code c))
    (hL : code.length = L := by first | rfl | (simp; try omega)) (ho : o1 = o := by omega)
    (hT : L ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; subst hL
  exact ⟨execs code, (detStraightLen code o1 code.length hb rfl).mono' (fun _ hsc => hsc ▸ hsafe)
    (fun _ _ hsc _ => by subst hsc; exact ⟨hPost, execs_touchedBelow htch⟩) hT⟩

theorem detTAt_noMem {o o1 la L T B : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c)
    (hCont : DetTAt (spec := spec) w M p (o1 + la) (L - la) (execs code c) Post (T - la) B)
    (hnm : isNoMemAll code = true := by decide)
    (hla : code.length = la := by first | rfl | (simp; try omega)) (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_straight hb hsafe (noMemAll_touchedBelow B hnm c) hCont hla ho hL hT

theorem detTAt_noMem_end {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c) (hPost : Post (execs code c))
    (hnm : isNoMemAll code = true := by decide)
    (hL : code.length = L := by first | rfl | (simp; try omega)) (ho : o1 = o := by omega)
    (hT : L ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_straight_end hb hsafe (noMemAll_touchedBelow B hnm c) hPost hL ho hT

theorem detTAt_step {o o1 la L tA T B : Nat} {c : RAMCfg numRegs} {Mid Post : RAMCfg numRegs → Prop}
    (hA : DetTAt (spec := spec) w M p o1 la c Mid tA B) (ho : o1 = o := by omega)
    (hCont : ∀ c1, Mid c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (hL : la ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; exact detTAt_seq (detTAt_mono hA hCont rfl le_rfl le_rfl) hL hT

theorem detTAt_step_end {o o1 L tA T B : Nat} {c : RAMCfg numRegs} {Mid Post : RAMCfg numRegs → Prop}
    (hA : DetTAt (spec := spec) w M p o1 L c Mid tA B) (ho : o1 = o := by omega)
    (hPost : ∀ c1, Mid c1 → Post c1) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; exact detTAt_mono hA hPost rfl hT le_rfl

theorem detTAt_step_detT {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA : RAMCfg numRegs → Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetT (spec := spec) w M p o1 la Pre g Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hCont : ∀ c1, Q c c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : la ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho
  have h1 : DetTAt (spec := spec) w M p o1 la c (Q c) tA B :=
    ⟨g, hA.mono' (fun _ hsc => hsc ▸ hc)
      (fun _ _ hsc ⟨hq, ht⟩ => by subst hsc; exact ⟨hq, ht.mono hBA⟩) le_rfl⟩
  exact detTAt_seq (detTAt_mono h1 hCont rfl le_rfl le_rfl) hL hT

theorem detTAt_step_detT_end {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA : RAMCfg numRegs → Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetT (spec := spec) w M p o1 la Pre g Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hPost : ∀ c1, Q c c1 → Post c1) (ho : o1 = o := by omega) (hL : la = L := by omega)
    (hT : tA ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; subst hL
  exact ⟨g, hA.mono' (fun _ hsc => hsc ▸ hc)
    (fun _ _ hsc ⟨hq, ht⟩ => by subst hsc; exact ⟨hPost _ hq, ht.mono hBA⟩) hT⟩

theorem detTAt_step_detTB {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA : RAMCfg numRegs → Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetTB (spec := spec) w M p o1 la Pre Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hCont : ∀ c1, Q c c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : la ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  let ⟨_, hg⟩ := hA; detTAt_step_detT hg hc hBA hCont ho hL hT

theorem detTAt_step_detTB_end {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA : RAMCfg numRegs → Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetTB (spec := spec) w M p o1 la Pre Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hPost : ∀ c1, Q c c1 → Post c1) (ho : o1 = o := by omega) (hL : la = L := by omega)
    (hT : tA ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  let ⟨_, hg⟩ := hA; detTAt_step_detT_end hg hc hBA hPost ho hL hT

theorem detTAt_step_detBT4 {o o1 N tA L T B : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA : RAMCfg numRegs → Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetBT4 (spec := spec) w M p o1 blk N Pre g Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hCont : ∀ c1, Q c c1 →
      DetTAt (spec := spec) w M p (o1 + blk.length) (L - blk.length) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : blk.length ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detT hA.det hc hBA hCont ho hL hT

theorem detTAt_step_detBT4_end {o o1 N tA L T B : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA : RAMCfg numRegs → Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetBT4 (spec := spec) w M p o1 blk N Pre g Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hPost : ∀ c1, Q c c1 → Post c1) (ho : o1 = o := by omega)
    (hL : blk.length = L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detT_end hA.det hc hBA hPost ho hL hT

theorem detTAt_step_detBT4Ex {o o1 N tA L T B : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA : RAMCfg numRegs → Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetBT4Ex (spec := spec) w M p o1 blk N Pre Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hCont : ∀ c1, Q c c1 →
      DetTAt (spec := spec) w M p (o1 + blk.length) (L - blk.length) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : blk.length ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  let ⟨_, hg⟩ := hA; detTAt_step_detBT4 hg hc hBA hCont ho hL hT

theorem detTAt_step_detBT4Ex_end {o o1 N tA L T B : Nat} {blk : List (RAMInstr numRegs)}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BA : RAMCfg numRegs → Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetBT4Ex (spec := spec) w M p o1 blk N Pre Q tA BA) (hc : Pre c) (hBA : BA c ≤ B)
    (hPost : ∀ c1, Q c c1 → Post c1) (ho : o1 = o := by omega)
    (hL : blk.length = L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  let ⟨_, hg⟩ := hA; detTAt_step_detBT4_end hg hc hBA hPost ho hL hT

theorem detTAt_const {o L T B : Nat} (r : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.const r k]) (hFit : Fits w k)
    (hCont : DetTAt (spec := spec) w M p (o + 1) (L - 1) (exec (.const r k) c) Post (T - 1) B)
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_noMem hb ⟨hFit, trivial⟩ hCont rfl rfl rfl hL hT

theorem detTAt_br_skip_true {o oB lb L T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[oB]? = some (.branch cnd (oB + lb + 1)))
    (hcnd : condHolds c cnd = true) (hPost : Post (goto c (oB + lb + 1)))
    (ho : oB = o := by omega) (hL : lb + 1 = L := by omega) (hT : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; subst hL; refine ⟨fun s => goto s (oB + lb + 1), det_of ?_⟩
  have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := oB) cnd (oB + lb + 1) hbr
    (by omega)).mono (Pre' := fun s => s.pc = oB ∧ s = c)
    (Post' := fun _ c' => c'.pc = oB + (lb + 1) ∧ Post c' ∧ TouchedBelow B c c') (fun _ h => h.1)
    (fun s c' ⟨_, hsc⟩ hc' => by
      subst hsc; simp only [hcnd, ↓reduceIte] at hc'; subst hc'
      exact ⟨by simp [goto]; omega, hPost, TouchedBelow.goto_self B _ _⟩) hT
  exact (CodeSpec.widen (lo := oB) (hi := oB + (lb + 1)) ⟨le_rfl, by omega⟩ h0
    (fun _ _ _ ⟨hpc', _⟩ => by simp only [InR]; omega)).congr_f fun s ⟨_, hsc⟩ => by
      subst hsc; simp [hcnd]

theorem detTAt_br_skip_false {o oB lb L T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[oB]? = some (.branch cnd (oB + lb + 1)))
    (hcnd : condHolds c cnd = false)
    (hB : DetTAt (spec := spec) w M p (oB + 1) lb (goto c (oB + 1)) Post (T - 1) B)
    (ho : oB = o := by omega) (hL : lb + 1 = L := by omega) (hT : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; subst hL; obtain ⟨gB, hgB⟩ := hB
  have hBS : CodeSpec (spec := spec) w M p (oB + 1) (oB + (lb + 1))
      (fun s => s.pc = oB + 1 ∧ s = goto c (oB + 1))
      (fun _ c' => c'.pc = oB + (lb + 1) ∧ Post c' ∧ TouchedBelow B c c') (T - 1)
      (fun s => pure (some (gB s))) := by
    rw [show oB + (lb + 1) = (oB + 1) + lb by omega]
    exact hgB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2.1, TouchedBelow.goto_left.mp h.2.2.2⟩) le_rfl
  have hBW := CodeSpec.widen (lo := oB) (hi := oB + (lb + 1)) ⟨by omega, le_rfl⟩ hBS
    (fun _ _ _ ⟨hpc, _⟩ => by simp only [InR]; omega)
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := oB) cnd (oB + lb + 1) hbr
    (by omega)).mono (Pre' := fun s => s.pc = oB ∧ s = c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  exact ⟨fun s => gB (goto s (oB + 1)), det_of (((CodeSpec.seq' (lo := oB) (hi := oB + (lb + 1))
    ⟨le_rfl, by omega⟩ hA hBW (fun s _ ⟨_, hsc⟩ h => by
      subst hsc; rw [h, hcnd]; exact ⟨by simp, rfl⟩)).congr_f fun s ⟨_, hsc⟩ => by
        subst hsc; simp [hcnd, obind_pure_some]).mono (fun _ h => h)
    (fun _ _ _ ⟨_, _, hc', hp⟩ => ⟨hc', hp⟩) (by omega))⟩

theorem detTAt_rawIte_true {o le lt L T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = true)
    (hT : DetTAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2)) Post (T - 2) B)
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detAt_rawIte_true hbr hj hcnd
    (detAt_mono hT (fun _ ⟨hp, ht⟩ => ⟨hp, TouchedBelow.goto_left.mp ht⟩) rfl le_rfl) hL hT2

theorem detTAt_rawIte_false {o le lt L T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = false)
    (hE : DetTAt (spec := spec) w M p (o + 1) le (goto c (o + 1))
      (fun c1 => Post (goto c1 (o + (le + 2 + lt)))) (T - 2) B)
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detAt_rawIte_false hbr hj hcnd (detAt_mono hE
    (fun _ ⟨hp, ht⟩ => ⟨hp, TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp ht)⟩)
    rfl le_rfl) hL hT2

theorem detTAt_rawIte_true_seq {o le lt lIte L tT T B : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = true)
    (hT : DetTAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2))
      (fun c1 => DetTAt (spec := spec) w M p (o + lIte) (L - lIte) c1 Post (T - (tT + 2)) B) tT B)
    (hlIte : le + 2 + lt = lIte := by omega) (hL : lIte ≤ L := by omega)
    (hTt : tT + 2 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_seq
    (detTAt_rawIte_true hbr hj hcnd (detTAt_reidx hT rfl rfl (by omega)) hlIte (by omega)) hL hTt

theorem detTAt_rawIte_false_seq {o le lt lIte L tE T B : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hcnd : condHolds c cnd = false)
    (hE : DetTAt (spec := spec) w M p (o + 1) le (goto c (o + 1))
      (fun c1 => DetTAt (spec := spec) w M p (o + lIte) (L - lIte)
        (goto c1 (o + (le + 2 + lt))) Post (T - (tE + 2)) B) tE B)
    (hlIte : le + 2 + lt = lIte := by omega) (hL : lIte ≤ L := by omega)
    (hTe : tE + 2 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_seq
    (detTAt_rawIte_false hbr hj hcnd (detTAt_reidx hE rfl rfl (by omega)) hlIte (by omega)) hL hTe

theorem detTAt_ite_true {o L T B : Nat} {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o)) (hcnd : condHolds c cnd = true)
    (hT : BlockAt p (o + e.length + 2) t →
      DetTAt (spec := spec) w M p (o + e.length + 2) t.length (goto c (o + e.length + 2))
        Post (T - 2) B)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT2 : 2 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  detTAt_rawIte_true hb'.left.singleton hb'.right.right.left.singleton hcnd
    (hT ((show o + 1 + e.length + 1 = o + e.length + 2 by omega) ▸ hb'.right.right.right)) hL hT2

theorem detTAt_ite_false {o L T B : Nat} {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o)) (hcnd : condHolds c cnd = false)
    (hE : BlockAt p (o + 1) e →
      DetTAt (spec := spec) w M p (o + 1) e.length (goto c (o + 1))
        (fun c1 => Post (goto c1 (o + (e.length + 2 + t.length)))) (T - 2) B)
    (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT2 : 2 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  detTAt_rawIte_false hb'.left.singleton hb'.right.right.left.singleton hcnd (hE hb'.right.left) hL hT2

theorem detTAt_ite_true1 {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T B : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t →
      DetTAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2))
        Post (T - 1) B)
    (ho : o1 = o := by omega) (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT1 : 1 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detAt_ite_true hb hc
    (fun hbT => detAt_mono (hT hbT) (fun _ ⟨hp, ht⟩ => ⟨hp, TouchedBelow.goto_left.mp ht⟩) rfl le_rfl)
    ho hL hT1

theorem detTAt_ite_true_seq {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o o1 lIte L tT T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1)) (hc : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t →
      DetTAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2))
        (fun c1 => DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte) c1 Post (T - (tT + 1)) B) tT B)
    (ho : o1 = o := by omega) (hlIte : e.length + 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT1 : tT + 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho
  exact detTAt_seq (la := lIte) (tA := tT + 1)
    (detTAt_ite_true1 hb hc (fun hbT => by simpa only [Nat.add_sub_cancel] using hT hbT)
      rfl hlIte (by omega)) hL hT1

theorem detTAt_ite_false_seq {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o o1 lIte L tE T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1)) (hc : condHolds c cnd = false)
    (hE : BlockAt p (o1 + 1) e →
      DetTAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1))
        (fun c1 => DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte)
          (goto c1 (o1 + lIte)) Post (T - (tE + 2)) B) tE B)
    (ho : o1 = o := by omega) (hlIte : e.length + 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT2 : tE + 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho
  exact detTAt_seq (la := lIte) (tA := tE + 2)
    (detTAt_ite_false hb hc (fun hbE => by
      simpa only [hlIte, Nat.add_sub_cancel] using hE hbE) hlIte (by omega)) hL hT2

theorem detTAt_ite_true_nil_seq {cnd : RAMCond numRegs} {e : List (RAMInstr numRegs)}
    {o o1 lIte L T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e [] o1)) (hc : condHolds c cnd = true)
    (hCont : DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte) (goto c (o1 + lIte)) Post (T - 1) B)
    (ho : o1 = o := by omega) (hlIte : e.length + 2 = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT1 : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_ite_true_seq (tT := 0) hb hc
    (fun _ => detTAt_done (by simpa only [← hlIte, Nat.add_assoc] using hCont))
    ho (by simpa using hlIte) hL hT1

theorem detTAt_ite_false_nil_seq {cnd : RAMCond numRegs} {t : List (RAMInstr numRegs)}
    {o o1 lIte L T B : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd [] t o1)) (hc : condHolds c cnd = false)
    (hCont : DetTAt (spec := spec) w M p (o1 + lIte) (L - lIte)
      (goto (goto c (o1 + 1)) (o1 + lIte)) Post (T - 2) B)
    (ho : o1 = o := by omega) (hlIte : 2 + t.length = lIte := by first | (simp; rfl) | omega)
    (hL : lIte ≤ L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_ite_false_seq (tE := 0) hb hc (fun _ => detTAt_done hCont) ho (by simpa using hlIte) hL hT2

theorem detTAt_ite_cases (P : Prop) [Decidable P] {cnd : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)} {o o1 L T B : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + e.length + 2) t →
      DetTAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2))
        Post (T - 1) B)
    (hE : ¬ P → BlockAt p (o1 + 1) e →
      DetTAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1))
        (fun c1 => Post (goto c1 (o1 + (e.length + 2 + t.length)))) (T - 2) B)
    (ho : o1 = o := by omega) (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT2 : 2 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B := by
  by_cases hP : P
  · exact detTAt_ite_true1 hb (hc.mpr hP) (hT hP) ho hL (by omega)
  · subst ho; exact detTAt_ite_false hb (Bool.eq_false_iff.mpr fun h => hP (hc.mp h)) (hE hP) hL hT2

theorem detTAt_const_ite_cases (P : Prop) [Decidable P] (r : Fin numRegs) (K : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o L T B : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o (.const r K :: iteCode cnd e t (o + 1)))
    (hFit : Fits w K) (hc : condHolds (exec (.const r K) c) cnd = true ↔ P)
    (hT : P → BlockAt p (o + 1 + e.length + 2) t →
      DetTAt (spec := spec) w M p (o + 1 + e.length + 2) t.length
        (goto (exec (.const r K) c) (o + 1 + e.length + 2)) Post (T - 2) B)
    (hE : ¬ P → BlockAt p (o + 2) e →
      DetTAt (spec := spec) w M p (o + 2) e.length (goto (exec (.const r K) c) (o + 2))
        (fun c1 => Post (goto c1 (o + 1 + (e.length + 2 + t.length)))) (T - 3) B)
    (hL : 1 + (e.length + 2 + t.length) = L := by first | rfl | (simp; try omega))
    (hT3 : 3 ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B := by
  have hb' : BlockAt p o ([.const r K] ++ iteCode cnd e t (o + 1)) := hb
  have hbI : BlockAt p (o + 1) (iteCode cnd e t (o + 1)) := hb'.right
  refine detTAt_const r K hb'.left hFit ?_ (by omega) (by omega)
  exact detTAt_ite_cases P hbI hc
    (fun hP hbT => by simpa only [show T - 1 - 1 = T - 2 by omega] using hT hP hbT)
    (fun hP hbE => by
      simpa only [show o + 1 + 1 = o + 2 by omega, show T - 1 - 2 = T - 3 by omega] using
        hE hP (by simpa only [show o + 1 + 1 = o + 2 by omega] using hbE))
    rfl (by omega) (by omega)

theorem detTAt_loop_done {o lb L T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hcnd : condHolds c cnd = true) (hPost : Post (goto c (o + lb + 2)))
    (hL : lb + 2 = L := by omega) (hT : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detAt_loop_done hbr hcnd ⟨hPost, TouchedBelow.goto_self B c _⟩ hL hT

theorem detTAt_loop_step {o lb L tB T B : Nat} {cnd : RAMCond numRegs} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + 1 + lb]? = some (.jump o)) (hcnd : condHolds c cnd = false)
    (hBody : DetTAt (spec := spec) w M p (o + 1) lb (goto c (o + 1))
      (fun c1 => DetTAt (spec := spec) w M p o (lb + 2) (goto c1 o) Post (T - (tB + 2)) B) tB B)
    (hL : lb + 2 = L := by omega) (hT : tB + 2 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detAt_loop_step hbr hjmp hcnd (detAt_mono hBody (fun _ ⟨hc1, ht1⟩ =>
    detAt_mono hc1 (fun _ ⟨hp, ht2⟩ =>
      ⟨hp, (TouchedBelow.goto_left.mp ht1).trans (TouchedBelow.goto_left.mp ht2)⟩) rfl le_rfl)
    rfl le_rfl) hL hT

theorem detTAt_while {α : Type} {o lb L T B : Nat} (cnd : RAMCond numRegs)
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hgoto : ∀ a c pc', St a c → St a (goto c pc')) (a0 : α) {c0 : RAMCfg numRegs} (hc0 : St a0 c0)
    (hdone : ∀ a, meas a = 0 → 1 ≤ cost a ∧ ∀ c, c.pc = o → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = o → St a c → condHolds c cnd = false) ∧
      ∃ a' tB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        ∀ c, St a c → DetTAt (spec := spec) w M p (o + 1) lb c (St a') tB B)
    {Post : RAMCfg numRegs → Prop}
    (hCont : ∀ a_end c_end, meas a_end = 0 → St a_end c_end →
      DetTAt (spec := spec) w M p (o + (lb + 2)) (L - (lb + 2)) c_end Post (T - cost a0) B)
    (hL : lb + 2 ≤ L := by omega) (hT : cost a0 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c0 Post T B := by
  let StT : α → RAMCfg numRegs → Prop := fun a c => St a c ∧ TouchedBelow B c0 c
  obtain ⟨a_end, hend0, g, hg⟩ := detWhileEx (spec := spec) (w := w) (M := M) (p := p) cnd
    StT meas cost hbr hj (fun a c pc' ⟨hs, ht⟩ => ⟨hgoto a c pc' hs, TouchedBelow.goto_right.mpr ht⟩)
    (fun a h0 => let ⟨hc1, hcd⟩ := hdone a h0; ⟨hc1, fun c hpc ⟨hs, _⟩ => hcd c hpc hs⟩)
    (fun a hpos => by
      obtain ⟨hcdF, a', tB, hlt, hcost, hbody⟩ := hstep a hpos
      refine ⟨fun c hpc ⟨hs, _⟩ => hcdF c hpc hs, a', tB, ?_⟩
      obtain ⟨gB, hgB⟩ := detAt_intro (Pre := StT a) (Q := fun _ c' => StT a' c') fun c ⟨hs, ht⟩ =>
        detAt_mono (hbody c hs) (fun _ ⟨hs', ht'⟩ => ⟨hs', ht.trans ht'⟩) rfl le_rfl
      exact ⟨gB, hlt, hcost, hgB⟩) a0
  have h1 : DetTAt (spec := spec) w M p o (lb + 2) c0 (St a_end) (cost a0) B :=
    ⟨g, hg.mono' (Pre' := fun s => s = c0)
      (fun s hsc => by subst hsc; exact ⟨hc0, TouchedBelow.refl B _⟩) (fun _ _ _ hst => hst) le_rfl⟩
  exact detTAt_seq (detTAt_mono h1 (hCont a_end · hend0) rfl le_rfl le_rfl) hL hT

theorem detTAt_for {o oL lb L T B : Nat} {c : RAMCfg numRegs} (cnd : RAMCond numRegs) (i0 lim : Nat)
    (St : Nat → RAMCfg numRegs → Prop) (cost : Nat → Nat) {Post : RAMCfg numRegs → Prop}
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2))) (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ idx c pc', St idx c → St idx (goto c pc')) (hi0 : i0 ≤ lim) (hSt0 : St i0 c)
    (hcEnd : 1 ≤ cost lim) (hdone : ∀ c', St lim c' → condHolds c' cnd = true)
    (hstep : ∀ idx, i0 ≤ idx → idx < lim → (∀ c', St idx c' → condHolds c' cnd = false) ∧
      ∃ tB, tB + 2 + cost (idx + 1) ≤ cost idx ∧
        ∀ c', St idx c' → DetTAt (spec := spec) w M p (oL + 1) lb c' (St (idx + 1)) tB B)
    (hCont : ∀ c1, St lim c1 →
      DetTAt (spec := spec) w M p (oL + (lb + 2)) (L - (lb + 2)) c1 Post (T - cost i0) B)
    (ho : oL = o := by omega) (hL : lb + 2 ≤ L := by omega) (hT : cost i0 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho
  have hLoop : ∀ k idx, i0 ≤ idx → idx + k = lim → ∀ c', St idx c' →
      DetTAt (spec := spec) w M p oL (lb + 2) c' (St lim) (cost idx) B := by
    intro k; induction k with
    | zero =>
      intro idx _ hlim c' hS; obtain rfl : idx = lim := by omega
      exact detTAt_loop_done hbr (hdone c' hS) (hgoto idx c' _ hS) rfl hcEnd
    | succ k ih =>
      intro idx hge hlim c' hS; obtain ⟨hcF, tB, hcost, hB⟩ := hstep idx hge (by omega)
      refine detTAt_loop_step (tB := tB) hbr hjmp (hcF c' hS) ?_ rfl (by omega)
      exact detTAt_mono (hB (goto c' (oL + 1)) (hgoto idx c' _ hS)) (fun c1 hS1 =>
        detTAt_mono (ih (idx + 1) (by omega) (by omega) (goto c1 oL) (hgoto (idx + 1) c1 oL hS1))
          (fun _ h => h) rfl (by omega) le_rfl) rfl le_rfl le_rfl
  exact detTAt_seq (la := lb + 2) (tA := cost i0)
    (detTAt_mono (hLoop (lim - i0) i0 le_rfl (by omega) c hSt0) hCont rfl le_rfl le_rfl) hL hT

theorem detTAt_for_fixed {o oL lb L tB T B : Nat} {c : RAMCfg numRegs} (cnd : RAMCond numRegs)
    (lo hi : Nat) (St : Nat → RAMCfg numRegs → Prop) {Post : RAMCfg numRegs → Prop}
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2))) (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ i c pc', St i c → St i (goto c pc')) (hle : lo ≤ hi) (hSt0 : St lo c)
    (hdone : ∀ c', St hi c' → condHolds c' cnd = true)
    (hstep : ∀ i, lo ≤ i → i < hi → (∀ c', St i c' → condHolds c' cnd = false) ∧
      ∀ c', St i c' → DetTAt (spec := spec) w M p (oL + 1) lb c' (St (i + 1)) tB B)
    (hCont : ∀ c1, St hi c1 →
      DetTAt (spec := spec) w M p (oL + (lb + 2)) (L - (lb + 2)) c1 Post
        (T - ((hi - lo) * (tB + 2) + 1)) B)
    (ho : oL = o := by omega) (hL : lb + 2 ≤ L := by omega)
    (hT : (hi - lo) * (tB + 2) + 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_for cnd lo hi St (fun i => (hi - i) * (tB + 2) + 1) hbr hjmp hgoto hle hSt0 (by omega)
    hdone (fun i hlo hlt => ⟨(hstep i hlo hlt).1, tB, by
      rw [show hi - i = (hi - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega,
      (hstep i hlo hlt).2⟩) hCont ho hL hT

theorem detT_loopInd {o lb B : Nat} (tB : Nat → Nat) (cnd : RAMCond numRegs)
    (Inv : Nat → RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetTB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (fun _ c' => Inv k c')
      (tB k) (fun _ => B)) :
    ∀ K, DetTB (spec := spec) w M p o (lb + 2) (Inv K) (fun _ c' => Inv 0 c')
      (loopT tB K) (fun _ => B) := fun K =>
  detTAt_intro fun c hc => by
    induction K generalizing c with
    | zero =>
      exact detTAt_loop_done hbr (hcnd0 (goto c o) (by simp [goto]) (hInv 0 c o hc))
        (hInv 0 c _ hc) rfl (by simp [loopT_zero])
    | succ K ih =>
      refine detTAt_loop_step (tB := tB K) hbr hj
        (hcndS K (goto c o) (by simp [goto]) (hInv (K + 1) c o hc)) ?_ rfl (by rw [loopT_succ]; omega)
      exact detTAt_step_detTB_end (hB K) (hInv (K + 1) c _ hc) le_rfl (fun c1 h1 =>
        detTAt_reidx (ih (goto c1 o) (hInv K c1 o h1)) rfl rfl (by rw [loopT_succ]; omega)) rfl rfl le_rfl

/-! ### Reusable `DetBT4` Primitives -/

theorem rdCode_detBT4 {o N : Nat} (hb : BlockAt p o rdCode) (a S B : Nat)
    (hw : 16 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) (haB : a + S / w + 1 < B)
    (hN : 9 ≤ N) :
    DetBT4 (spec := spec) w M p o rdCode N
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xB = 511)
      (execs rdCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ BitCopy.Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9)
      19 (fun _ => B) :=
  rd_detBT4 o N B hb a S hw hfa hfS haB (le_trans (by decide : maxFields rdCode ≤ 9) hN)

theorem setupCode_detBT4 {o N : Nat} (hb : BlockAt p o (setupCode w))
    (fp hp L a S E f B : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool)
    (hw : 16 ≤ w) (hfh : Fits w (hp + 1)) (hB : hp + 1 < B) (hN : max w 9 ≤ N) :
    DetBT4 (spec := spec) w M p o (setupCode w) N
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ c.data.regs u3 = L ∧ c.data.regs xA = a ∧
        c.data.regs xS = S ∧ c.data.regs xE = E ∧ c.data.regs xF = f)
      (execs (setupCode w))
      (fun _ c' => SegSt w fp hp L m0 q0 cont 0 c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S ∧ c'.data.regs xE = E ∧ c'.data.regs xF = f)
      13 (fun _ => B) :=
  detBT4_of_detB_touched hb (setup_det o hb fp hp L a S E f m0 q0 cont hw hfh)
    (fun c _ ⟨_, _, hH, _, _, _, _, _, _⟩ => execs_touchedBelow (by
      simp +decide only [setupCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hH, true_and, and_true]
      exact ⟨by omega, hB⟩)) (by ram_smallp [setupCode]) (by ram_qfree [setupCode])

theorem finCode_detBT4 {o N : Nat} (dst : Nat) (hb : BlockAt p o (finCode dst))
    (fp hp L B : Nat) (hw : 16 ≤ w) (hL1 : 1 ≤ L) (hfL : Fits w L)
    (hfd : Fits w (fp + dst)) (hfh : Fits w (hp + (L - 1) / w + 1 + 1))
    (hB : hp < B) (hBf : fp + dst < B) (hN : max dst 2 ≤ N) :
    DetBT4 (spec := spec) w M p o (finCode dst) N
      (fun c => c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧ c.data.mem hp = L)
      (execs (finCode dst))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp + 1 + wordsFor w L ∧ c'.data.mem = Function.update c.data.mem (fp + dst) hp)
      10 (fun _ => B) :=
  detBT4_of_detB_touched hb (fin_det o dst hb fp hp L hw hL1 hfL hfd hfh)
    (fun c _ ⟨hF, hH, _, _⟩ => execs_touchedBelow (by
      simp +decide only [finCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hF, hH, true_and, and_true]
      exact ⟨hB, hBf⟩)) (by ram_smallp [finCode]) (by ram_qfree [finCode])

theorem litCode_detBT4 {o N : Nat} (g : Nat) (hb : BlockAt p o (litCode g))
    (fp hp L B : Nat) (m0 : Nat → Nat) (q0 a S E f : Nat) (hw : 16 ≤ w) (hg : g < 2 ^ 9)
    (hB : hp + 1 < B) (hN : max g 9 ≤ N) :
    DetBT4 (spec := spec) w M p o (litCode g) N
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a S E f) (execs (litCode g))
      (fun _ c' => PassSt w fp hp L m0 q0 (fun i => g.testBit i) 9 a S E f c') 3 (fun _ => B) :=
  detBT4_of_detB_touched hb (lit_det o g hb fp hp L m0 q0 a S E f hw hg)
    (fun c _ hP => execs_touchedBelow (by
      have hD : c.data.regs xD = hp + 1 := hP.1.2.2.2.2.2.2.1
      simp +decide only [litCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        Function.update_apply, ite_false, hD, true_and, and_true]
      exact hB)) (by ram_smallp [litCode]) (by ram_qfree [litCode])

theorem seg_loop_detBT4 {oL Nbound : Nat} (hb : BlockAt p oL (copyLoop oL))
    (fp hp L B : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P0 a S0 N f : Nat)
    (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (hp + 1 + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < hp)
    (hdB : hp + 1 + (P0 + 9 * N) / w + 1 < B) (hN : oL + 38 ≤ Nbound) :
    DetBT4Ex (spec := spec) w M p oL (copyLoop oL) Nbound
      (PassSt w fp hp L m0 q0 cont P0 a S0 (S0 + 9 * N) f)
      (fun _ c' => SegSt w fp hp L m0 q0
        (fun i => if i < P0 then cont i else sb w m0 a (S0 + (i - P0))) (P0 + 9 * N) c' ∧
        c'.data.regs xF = f) (N * 38 + 1) (fun _ => B) := by
  obtain ⟨g, hg⟩ := seg_loop (spec := spec) (M := M) (p := p) oL hb fp hp L m0 q0 cont P0 a S0 N f hw hfS0 hfa hfP0 hfd hsrc
  have hmf : maxFields (copyLoop oL) ≤ Nbound := by
    have : maxFields (copyLoop oL) ≤ oL + 38 := by simp [copyLoop, BitCopy.bodyCode, rdCode, wrCode, BitCopy.stepCode, maxFields, maxField]
    omega
  have mkC (m : Nat → Nat) (rg : Fin numRegs → Nat) := copyLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p) oL Nbound B hb a (hp + 1)
    S0 P0 N m rg q0 hw hfS0 hfa hfP0 hfd (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
    (fun t ht => by have := Nat.div_le_div_right (c := w) (show P0 + t ≤ P0 + 9 * N by omega); omega) hmf
  have hC0 := mkC m0 (fun _ => 0)
  refine ⟨g, detBT4_of_detB_touched hb hg (fun c hpc hP => ?_) hC0.toSmallP hC0.toQFree⟩
  have ⟨⟨hq, _, _, hW, hMk, hB', hD, hP0, _, _, _, hinv⟩, hA, hS, hE, _⟩ := hP
  exact touchedBelow_of_det
    (hg.mono' (Pre' := fun s => s = c) (Q' := fun _ _ => True) (fun _ h => by subst h; exact hP) (fun _ _ _ _ => trivial) le_rfl)
    ((mkC c.data.mem c.data.regs).toBlockTouched.mono (Pre' := fun s => s = c) (fun _ _ h => by
      subst h; exact ⟨le_rfl, hq, hW, hMk, hA, hD, hE, hB',
        by simpa using hS, by simpa using hP0, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ ht => by omega, by simpa using hinv⟩) (fun _ _ _ => le_rfl)) hpc rfl

theorem tail_detBT4 {oL Nbound : Nat} (dst : Nat) (hb : BlockAt p oL (tailCode oL dst))
    (fp hp L hb0 B : Nat) (m0 : Nat → Nat) (q0 : Nat) (cont : Nat → Bool) (P0 a S0 N f : Nat)
    (bs : List Bool) (hw : 16 ≤ w) (hL : bs.length = L) (hPN : P0 + 9 * N + 1 = L)
    (hcont : ∀ i, i < P0 → cont i = bs.getD i false)
    (hmatch : ∀ t, t < 9 * N → sb w m0 a (S0 + t) = bs.getD (P0 + t) false)
    (hlast : bs.getD (L - 1) false = false) (hdst : fp + dst < hb0) (hbh : hb0 ≤ hp)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1)) (hfL : Fits w L)
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfd : Fits w (fp + dst))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < hp)
    (hdB : hp + 1 + (L - 1) / w + 1 < B) (hN : max dst (oL + 38) ≤ Nbound) :
    DetBT4Ex (spec := spec) w M p oL (tailCode oL dst) Nbound
      (PassSt w fp hp L m0 q0 cont P0 a S0 (S0 + 9 * N) f)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c') (N * 38 + 1 + 10) (fun _ => B) := by
  have hz := Nat.zero_le ((L - 1) / w)
  obtain ⟨g, hg⟩ := tail_det (spec := spec) (M := M) (p := p) oL dst hb fp hp L hb0 m0 q0 cont P0 a S0 N f bs hw hL hPN hcont hmatch hlast hdst hbh hfS0 hfa hfL hfh hfd hsrc
  obtain ⟨hbL, hbF⟩ := blockAt_split (oB := oL + 38) (hb : BlockAt p oL _) (by simp [copyLoop])
  obtain ⟨_, hg1⟩ := seg_loop_detBT4 (spec := spec) (M := M) (Nbound := Nbound) hbL fp hp L B m0 q0
    cont P0 a S0 N f hw hfS0 hfa (fits_mono hfL (by omega))
    (fits_mono hfh (by rw [show P0 + 9 * N = L - 1 by omega]; omega)) hsrc
    (by rw [show P0 + 9 * N = L - 1 by omega]; exact hdB) (by omega)
  have h12 := detBT4_seq hg1 (finCode_detBT4 (spec := spec) (M := M) (N := Nbound) dst hbF fp hp L B hw (by omega)
    hfL hfd hfh (by omega) (by omega) (by omega))
    (fun _ _ _ ⟨hS, _⟩ => ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  exact ⟨g, detBT4_of_detB hb hg h12.toBlockTouched h12.toSmallP h12.toQFree⟩

theorem shape_detBT4 {Nbound : Nat} (dst o : Nat) (pro : List (RAMInstr numRegs))
    (mid : Nat → List (RAMInstr numRegs)) (ml : Nat) (hml : (mid (o + pro.length + 13)).length = ml)
    (hb : BlockAt p o (shape w pro mid ml dst o))
    (Pre : RAMCfg numRegs → Prop) (fp hp L hb0 B : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (a1 S1 E1 f1 : Nat) (cont : Nat → Bool) (P0 a2 S2 N f2 : Nat) (bs : List Bool) (tp tm : Nat)
    (hpro : DetBT4Ex (spec := spec) w M p o pro Nbound Pre
      (fun _ c' => ProPost fp hp m0 q0 L a1 S1 E1 f1 c') tp (fun _ => B))
    (hmid : DetBT4Ex (spec := spec) w M p (o + pro.length + 13) (mid (o + pro.length + 13)) Nbound
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a1 S1 E1 f1)
      (fun _ c' => PassSt w fp hp L m0 q0 cont P0 a2 S2 (S2 + 9 * N) f2 c') tm (fun _ => B))
    (hw : 16 ≤ w) (hL : bs.length = L) (hPN : P0 + 9 * N + 1 = L)
    (hcont : ∀ i, i < P0 → cont i = bs.getD i false)
    (hmatch : ∀ t, t < 9 * N → sb w m0 a2 (S2 + t) = bs.getD (P0 + t) false)
    (hlast : bs.getD (L - 1) false = false) (hdst : fp + dst < hb0) (hbh : hb0 ≤ hp)
    (hfS0 : Fits w (S2 + 9 * N)) (hfa : Fits w (a2 + (S2 + 9 * N) / w + 1)) (hfL : Fits w L)
    (hfh : Fits w (hp + (L - 1) / w + 1 + 1)) (hfd : Fits w (fp + dst))
    (hsrc : ∀ i, i < S2 + 9 * N → a2 + i / w < hp) (hdB : hp + 1 + (L - 1) / w + 1 < B)
    (hN : max w (max dst (o + pro.length + 13 + ml + 38)) ≤ Nbound) :
    DetBT4Ex (spec := spec) w M p o (shape w pro mid ml dst o) Nbound Pre
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c')
      (tp + 13 + tm + (N * 38 + 1 + 10)) (fun _ => B) := by
  have hz := Nat.zero_le ((L - 1) / w); obtain ⟨_, hgp⟩ := hpro; obtain ⟨gm, hgm⟩ := hmid
  have h12 := detBT4_seq hgp (setupCode_detBT4 (spec := spec) (M := M) (N := Nbound) hb.left.left.right fp hp L a1 S1 E1
    f1 B m0 q0 (fun _ => false) hw (fits_mono hfh (by omega)) (by omega) (by omega))
    (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hlen12 : o + (pro ++ setupCode w).length = o + pro.length + 13 := by simp [setupCode_length]; omega
  have hgm' : DetBT4 (spec := spec) w M p (o + (pro ++ setupCode w).length) (mid (o + pro.length + 13)) Nbound
      (PassSt w fp hp L m0 q0 (fun _ => false) 0 a1 S1 E1 f1) gm
      (fun _ c' => PassSt w fp hp L m0 q0 cont P0 a2 S2 (S2 + 9 * N) f2 c') tm (fun _ => B) := by
    rw [hlen12]; exact hgm
  have h123 := detBT4_seq h12 hgm' (fun _ _ _ ⟨_, h⟩ => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hlen123 : o + (pro ++ setupCode w ++ mid (o + pro.length + 13)).length = o + pro.length + 13 + ml := by
    simp [setupCode_length, hml]; omega
  obtain ⟨gt, hgt⟩ := tail_detBT4 (spec := spec) (M := M) (Nbound := Nbound) dst (hlen123 ▸ hb.right) fp hp L hb0 B
    m0 q0 cont P0 a2 S2 N f2 bs hw hL hPN hcont hmatch hlast hdst hbh hfS0 hfa hfL hfh hfd hsrc hdB (by omega)
  have hgt' : DetBT4 (spec := spec) w M p (o + (pro ++ setupCode w ++ mid (o + pro.length + 13)).length)
      (tailCode (o + pro.length + 13 + ml) dst) Nbound
      (PassSt w fp hp L m0 q0 cont P0 a2 S2 (S2 + 9 * N) f2) gt
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 L bs c') (N * 38 + 1 + 10) (fun _ => B) := by
    rw [hlen123]; exact hgt
  exact ⟨_, (detBT4_seq h123 hgt' (fun _ _ _ ⟨_, hP⟩ => hP)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono' (fun _ h => h) (fun _ _ _ h => h.2) (by omega)⟩

end DetTAtLib

/-! ## 1. Code -/

@[expose] def spqrPro1 (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.const u5 1, .load u2 u1, .bin .add u2 u2 u5, .load xA u2, .bin .add u1 u1 u5, .load u1 u1,
   .load u2 u1, .bin .add u2 u2 u5, .load u2 u2, .const u3 32, .bin .shiftLeft u3 u5 u3,
   .bin .sub u4 u3 u5, .bin .and xF u2 u4, .bin .add u3 u3 u5, .bin .mul u3 u4 u3,
   .bin .and xA xA u3, .bin .add xF xF u5, .bin .add xF xF u5, .bin .add u1 u1 u5]

@[expose] def spqrPro2 (w : Nat) : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .bin .sub xE u2 u5, .const u2 576, .bin .sub u2 xE u2,
   .bin .sub xE xE u2, .bin .add xS u1 u5, .bin .add xD regHp u5, .const u2 3, .store xD u2,
   .const xP 9, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5, .bin .add xMask u2 xMask, .const xB 511, .copy u1 u5, .const u4 0]

@[expose] def spqrPro (dst w : Nat) : List (RAMInstr numRegs) := spqrPro1 dst ++ spqrPro2 w
@[expose] def sfxArm : List (RAMInstr numRegs) := rdCode ++ [.const u5 9, .bin .add xS xS u5]
@[expose] def varPre : List (RAMInstr numRegs) :=
  [.const u1 128, .const u5 1, .bin .mod u3 xA u1, .bin .div xA xA u1]
@[expose] def p0End : List (RAMInstr numRegs) := [.const u4 2, .bin .sub xA xF u4, .copy xF u5]
@[expose] def p1End : List (RAMInstr numRegs) := [.copy xA xS, .const xS 0, .const xF 0]
@[expose] def lastIte (o : Nat) : List (RAMInstr numRegs) := iteCode (.eq xF u5) p0End p1End o
@[expose] def varMid (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq xA u4) [.bin .add u3 u3 u1] (lastIte (o + 3)) o
@[expose] def varPost : List (RAMInstr numRegs) := [.bin .add u3 u3 u3, .bin .add u3 u3 u5]
@[expose] def varArm (o : Nat) : List (RAMInstr numRegs) := varPre ++ varMid (o + 4) ++ varPost
@[expose] def dispIte (o : Nat) : List (RAMInstr numRegs) := iteCode (.lt u4 xF) sfxArm (varArm (o + 23)) o
@[expose] def wrStep : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add xP xP u5, .bin .sub u1 xE xS, .bin .add u1 u1 xF, .const u4 0]
@[expose] def wrTail : List (RAMInstr numRegs) := wrCode ++ wrStep
@[expose] def spqrBody (oB : Nat) : List (RAMInstr numRegs) := dispIte oB ++ wrTail
@[expose] def spqrLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u4) (oL + 59 + 2) :: (spqrBody (oL + 1) ++ [.jump oL])
@[expose] def spqrClose (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u2 1, .bin .add u3 xP u2, .store regHp u3, .bin .div u1 xP xW, .const u3 dst,
   .bin .add u3 regFp u3, .store u3 regHp, .bin .add regHp xD u1, .bin .add regHp regHp u2]
@[expose] def spqrFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  spqrPro dst w ++ spqrLoop (o + 41) ++ spqrClose dst
@[expose] def spqrExtra : Nat := 4000

@[simp] theorem spqrBody_length (oB : Nat) : (spqrBody oB).length = 59 := rfl
@[simp] theorem spqrLoop_length (oL : Nat) : (spqrLoop oL).length = 61 := rfl
@[simp] theorem spqrFin_length (w dst o : Nat) : (spqrFin w dst o).length = 111 := rfl

/-! ## 2. Arithmetic and bit-stream helpers -/

section Helpers

theorem fits_64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem shl_32 : (1 : Nat) <<< 32 = 2 ^ 32 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
theorem mul_mask_64 : (2 ^ 32 - 1) * (2 ^ 32 + 1) = 2 ^ 64 - 1 := by decide

theorem loopT_const (c K : Nat) : loopT (fun _ => c) K = (c + 2) * K + 1 := by
  induction K with
  | zero => simp [loopT_zero]
  | succ K ih => rw [loopT_succ, ih, Nat.mul_succ]; omega

private theorem byte1_testBit (t : Nat) (ht : t < 9) :
    (3 : Nat).testBit t = (true :: BitCodec.encode (1#8 : BitVec 8)).getD t false := by
  interval_cases t <;> decide

private theorem fl_vbyte_getD :
    ∀ (xs : List (BitVec 8)) (n : Nat), (∀ j (hj : j < xs.length), (xs[j]'hj).toNat = vbyte n j) →
      ∀ t, t < 9 * xs.length → (fl xs).getD t false = vB n t
  | [], _, _, _, ht => by simp at ht
  | b :: xs, n, hb, t, ht => by
    have h9 : (true :: BitCodec.encode b).length = 9 := by simp [BitCodec.encode]
    rw [fl_cons]; by_cases ht9 : t < 9
    · rw [gD_app_l (by rw [h9]; exact ht9)]
      rcases t with _ | r
      · simp [vB]
      · simp only [List.getD_cons_succ, vB, show (r + 1) % 9 = r + 1 by omega,
          show r + 1 ≠ 0 by omega, ite_false, show (r + 1) / 9 = 0 by omega, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [BitCodec.encode]; omega),
          Option.getD_some, ← hb 0 (by simp)]; simp only [BitCodec.encode, List.getElem_ofFn]; rfl
    · rw [gD_app_r (by rw [h9]; omega), h9]; simp only [List.length_cons] at ht
      rw [fl_vbyte_getD xs (n / 128) (fun j hj => by rw [vbyte_succ]; exact hb (j + 1) (by simp; omega))
        (t - 9) (by omega)]
      unfold vB; rw [show (t - 9) % 9 = t % 9 by omega, vbyte_succ, show (t - 9) / 9 + 1 = t / 9 by omega]

private theorem vB_testBit_frame (n j t : Nat) (ht : t < 9) :
    (2 * vbyte n j + 1).testBit t = vB n (9 * j + t) := by
  unfold vB; rw [show (9 * j + t) % 9 = t by omega, show (9 * j + t) / 9 = j by omega]
  rcases t with _ | r
  · simp
  · simp only [show r + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]; exact frame_testBit_succ _ _

end Helpers

/-! ## 3. Blocks and unified `spqr_detTB` proof -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private def PhaseSt (n₁ n₂ N₁ N₂ pSfx done : Nat) (c : RAMCfg numRegs) : Prop :=
  if done < N₁ then
    c.data.regs xF = n₂ + 2 ∧ c.data.regs xA = n₁ / 128 ^ done ∧ c.data.regs xS = pSfx + 1
  else if done < N₁ + N₂ then
    c.data.regs xF = 1 ∧ c.data.regs xA = n₂ / 128 ^ (done - N₁) ∧ c.data.regs xS = pSfx + 1
  else
    c.data.regs xF = 0 ∧ c.data.regs xA = pSfx + 1 ∧ c.data.regs xS = 9 * (done - N₁ - N₂)

private def SpqrInv (w fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (cont : Nat → Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let done := N₁ + N₂ + ns' - k
  k ≤ N₁ + N₂ + ns' ∧ c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
  c.data.regs u4 = 0 ∧ (c.data.regs u1 = 0 ↔ k = 0) ∧
  (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
  (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
  c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w) ∧
  PhaseSt n₁ n₂ N₁ N₂ pSfx done c

private def PreWr (w fp hp n₁ n₂ N₁ N₂ pSfx ns' : Nat) (m0 : Nat → Nat) (q0 : Nat)
    (cont : Nat → Bool) (done g : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xP = 9 * (1 + done) ∧ c.data.regs xE = 9 * ns' ∧
  c.data.regs u3 = g ∧ (∀ x, x ≤ hp → c.data.mem x = m0 x) ∧
  (∀ i, i < 9 * (1 + done) → sb w c.data.mem (hp + 1) i = cont i) ∧
  c.data.mem (hp + 1 + 9 * (1 + done) / w) < 2 ^ (9 * (1 + done) % w) ∧
  PhaseSt n₁ n₂ N₁ N₂ pSfx (done + 1) c

private abbrev baseRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP, xE]
private theorem baseRegs_lt : ∀ r ∈ baseRegs, r.val < 11 := by decide

private theorem preWr_of_inv {fp hp n₁ n₂ N₁ N₂ pSfx ns' q0 done g : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c0 c : RAMCfg numRegs}
    (hc0 : SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c0)
    (hd : done ≤ N₁ + N₂ + ns') (hq : c.queries = c0.queries) (hm : c.data.mem = c0.data.mem)
    (hk : ∀ r ∈ baseRegs, c.data.regs r = c0.data.regs r)
    (hu3 : c.data.regs u3 = g) (hph : PhaseSt n₁ n₂ N₁ N₂ pSfx (done + 1) c) :
    PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g c := by
  obtain ⟨_, hq0, hfp, hhp, hW, hMk, hB, hD, hP, hE, _, _, hlow, hcp, hinv, _⟩ := hc0
  rw [show N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done by omega] at hP hcp hinv
  exact ⟨hq.trans hq0, (hk regFp (by decide)).trans hfp, (hk regHp (by decide)).trans hhp,
    (hk xW (by decide)).trans hW, (hk xMask (by decide)).trans hMk, (hk xB (by decide)).trans hB,
    (hk xD (by decide)).trans hD, (hk xP (by decide)).trans hP, (hk xE (by decide)).trans hE,
    hu3, hm ▸ hlow, hm ▸ hcp, hm ▸ hinv, hph⟩

private theorem iteParts {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (iteCode cnd e t o)) :
    p[o]? = some (.branch cnd (o + e.length + 2)) ∧ BlockAt p (o + 1) e ∧
    p[o + 1 + e.length]? = some (.jump (o + (e.length + 2 + t.length))) ∧
    BlockAt p (o + e.length + 2) t :=
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  ⟨hb'.left.singleton, hb'.right.left, hb'.right.right.left.singleton,
    (show o + 1 + e.length + 1 = o + e.length + 2 by omega) ▸ hb'.right.right.right⟩

local macro "step_exec" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [execs, exec, SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow,
    set_regs, set_mem, RAMBinOp.eval, goto, Function.update_apply, ite_true, ite_false,
    true_and, and_true, $ls,*])

private def spqrPro1a (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1, .const u5 1, .load u2 u1,
   .bin .add u2 u2 u5, .load xA u2, .bin .add u1 u1 u5, .load u1 u1, .load u2 u1,
   .bin .add u2 u2 u5, .load u2 u2]

private def spqrPro1b : List (RAMInstr numRegs) :=
  [.const u3 32, .bin .shiftLeft u3 u5 u3, .bin .sub u4 u3 u5, .bin .and xF u2 u4,
   .bin .add u3 u3 u5, .bin .mul u3 u4 u3, .bin .and xA xA u3, .bin .add xF xF u5,
   .bin .add xF xF u5, .bin .add u1 u1 u5]

private def spqrPro2a : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .bin .sub xE u2 u5, .const u2 576, .bin .sub u2 xE u2,
   .bin .sub xE xE u2, .bin .add xS u1 u5, .bin .add xD regHp u5, .const u2 3, .store xD u2]

private def spqrPro2b (w : Nat) : List (RAMInstr numRegs) :=
  [.const xP 9, .const xW w, .bin .sub xMask xW u5, .bin .shiftLeft u2 u5 xMask,
   .bin .sub xMask u2 u5, .bin .add xMask u2 xMask, .const xB 511, .copy u1 u5, .const u4 0]

private abbrev ProSt1 (fp hp v2 pEp pIdx q0 : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs u1 = v2 ∧ c.data.regs u2 = m0 (pIdx + 1) ∧ c.data.regs u5 = 1 ∧
  c.data.regs xA = m0 (pEp + 1)

private abbrev ProSt2 (fp hp v2 pEp pIdx q0 : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.mem = m0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs u5 = 1 ∧ c.data.regs u1 = v2 + 1 ∧
  c.data.regs xA = m0 (pEp + 1) % 2 ^ 64 ∧ c.data.regs xF = m0 (pIdx + 1) % 2 ^ 32 + 2

private abbrev ProSt3 (fp hp pEp pIdx pSfx ns q0 : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.mem = Function.update m0 (hp + 1) 3 ∧
  c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs u5 = 1 ∧
  c.data.regs xA = m0 (pEp + 1) % 2 ^ 64 ∧ c.data.regs xF = m0 (pIdx + 1) % 2 ^ 32 + 2 ∧
  c.data.regs xD = hp + 1 ∧ c.data.regs xE = 9 * min ns 64 ∧ c.data.regs xS = pSfx + 1

private theorem spqrPro_p1a {dst o fp hp v v2 pEp pIdx f0 q0 B : Nat}
    {m0 : Nat → Nat} {c0 : RAMCfg numRegs}
    (hb : BlockAt p o (spqrPro1a dst)) (hc0 : ProPre fp hp m0 q0 f0 c0) (hw : 64 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpEp : m0 v = pEp) (hv2 : m0 (v + 1) = v2)
    (hpIdx : m0 v2 = pIdx) (hfp : Fits w hp)
    (h1 : fp + (dst + 1) ≤ hp ∧ v + 1 ≤ hp ∧ v2 + 1 ≤ hp ∧ pEp + 1 ≤ hp ∧ pIdx + 1 ≤ hp)
    (hBhp : hp + 1 < B) :
    DetTAt (spec := spec) w M p o 12 c0 (ProSt1 fp hp v2 pEp pIdx q0 m0) 12 B := by
  obtain ⟨hq0, hfp0, hhp0, hm0, _⟩ := hc0
  refine detTAt_straight_end hb ?_ ?_ ?_ rfl rfl (by omega)
  · step_exec [spqrPro1a, hfp0, hm0, hv, hpEp, hv2, hpIdx]
    exact ⟨fits_mono hfp (by omega), fits_mono hfp (by omega), fits_64 hw (by decide),
      fits_mono hfp (by omega), fits_mono hfp (by omega), fits_mono hfp (by omega)⟩
  · step_exec [spqrPro1a, hfp0, hm0, hv, hpEp, hv2, hpIdx]; omega
  · exact ⟨(execs_queries _ _).trans hq0, (execs_noStore _ c0 rfl).trans hm0,
      (execs_avoidReg regFp _ c0 rfl).trans hfp0, (execs_avoidReg regHp _ c0 rfl).trans hhp0,
      by step_exec [spqrPro1a, hfp0, hm0, hv, hv2],
      by step_exec [spqrPro1a, hfp0, hm0, hv, hv2, hpIdx],
      by step_exec [spqrPro1a],
      by step_exec [spqrPro1a, hfp0, hm0, hv, hpEp]⟩

private theorem spqrPro_p1b {o fp hp v2 pEp pIdx q0 B : Nat}
    {m0 : Nat → Nat} {c1 : RAMCfg numRegs}
    (hb : BlockAt p o spqrPro1b) (hc1 : ProSt1 fp hp v2 pEp pIdx q0 m0 c1) (hw : 64 ≤ w)
    (hfp : Fits w hp) (hv2hp : v2 + 1 ≤ hp) :
    DetTAt (spec := spec) w M p o 10 c1 (ProSt2 fp hp v2 pEp pIdx q0 m0) 10 B := by
  obtain ⟨hq1, hm1, hfp1, hhp1, hu1_1, hu2_1, hu5_1, hxA_1⟩ := hc1
  have hm32 := and_two_pow_sub_one (m0 (pIdx + 1)) 32
  have hm64 := and_two_pow_sub_one (m0 (pEp + 1)) 64
  have hn₂lt : m0 (pIdx + 1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  refine detTAt_noMem_end hb ?_ ?_ rfl rfl rfl (by omega)
  · step_exec [spqrPro1b, hu1_1, hu2_1, hu5_1, hxA_1, shl_32, mul_mask_64, hm32, hm64]
    exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by omega),
      fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (Nat.mod_lt _ (by norm_num)),
      fits_64 hw (by omega), fits_64 hw (by omega), fits_mono hfp (by omega)⟩
  · exact ⟨(execs_queries _ _).trans hq1, (execs_noStore _ c1 rfl).trans hm1,
      (execs_avoidReg regFp _ c1 rfl).trans hfp1, (execs_avoidReg regHp _ c1 rfl).trans hhp1,
      (execs_avoidReg u5 _ c1 rfl).trans hu5_1,
      by step_exec [spqrPro1b, hu1_1, hu5_1],
      by step_exec [spqrPro1b, hu5_1, hxA_1, shl_32, mul_mask_64, hm64],
      by step_exec [spqrPro1b, hu2_1, hu5_1, shl_32, hm32]⟩

private theorem spqrPro_p2a {o fp hp v2 pEp pIdx pSfx ns q0 B : Nat}
    {m0 : Nat → Nat} {c2 : RAMCfg numRegs}
    (hb : BlockAt p o spqrPro2a) (hc2 : ProSt2 fp hp v2 pEp pIdx q0 m0 c2) (hw : 64 ≤ w)
    (hpSfx : m0 (v2 + 1) = pSfx) (hLsfx : m0 pSfx = 9 * ns + 1)
    (hfp : Fits w hp) (hfLsfx : Fits w (9 * ns + 1)) (hfh : Fits w (hp + 1))
    (h1 : v2 + 1 ≤ hp ∧ pSfx + 1 ≤ hp) (hBhp : hp + 1 < B) :
    DetTAt (spec := spec) w M p o 10 c2 (ProSt3 fp hp pEp pIdx pSfx ns q0 m0) 10 B := by
  obtain ⟨hq2, hm2, hfp2, hhp2, hu5_2, hu1_2, hxA_2, hxF_2⟩ := hc2
  have hclamp : 9 * ns - (9 * ns - 576) = 9 * min ns 64 := by omega
  refine detTAt_straight_end hb ?_ ?_ ?_ rfl rfl (by omega)
  · step_exec [spqrPro2a, hhp2, hm2, hu1_2, hu5_2, hpSfx, hLsfx, Nat.add_sub_cancel, hclamp]
    exact ⟨fits_mono hfLsfx (by omega), fits_64 hw (by decide), fits_mono hfLsfx (by omega),
      fits_64 hw (by omega), fits_mono hfp (by omega), hfh, fits_64 hw (by decide)⟩
  · step_exec [spqrPro2a, hhp2, hm2, hu1_2, hu5_2, hpSfx]; omega
  · exact ⟨(execs_queries _ _).trans hq2,
      by change (execs spqrPro2a c2).data.mem = _; step_exec [spqrPro2a, hhp2, hm2, hu5_2],
      (execs_avoidReg regFp _ c2 rfl).trans hfp2, (execs_avoidReg regHp _ c2 rfl).trans hhp2,
      (execs_avoidReg u5 _ c2 rfl).trans hu5_2, (execs_avoidReg xA _ c2 rfl).trans hxA_2,
      (execs_avoidReg xF _ c2 rfl).trans hxF_2,
      by step_exec [spqrPro2a, hhp2, hu5_2],
      by step_exec [spqrPro2a, hm2, hu1_2, hu5_2, hpSfx, hLsfx, Nat.add_sub_cancel, hclamp],
      by step_exec [spqrPro2a, hm2, hu1_2, hu5_2, hpSfx]⟩

private theorem spqrPro_p2b {o fp hp pEp pIdx pSfx N₁ N₂ ns q0 B : Nat}
    {m0 : Nat → Nat} {cont : Nat → Bool} {c3 : RAMCfg numRegs}
    (hb : BlockAt p o (spqrPro2b w)) (hc3 : ProSt3 fp hp pEp pIdx pSfx ns q0 m0 c3) (hw : 64 ≤ w)
    (hN1 : 1 ≤ N₁) (hc0b : ∀ i, i < 9 → (3 : Nat).testBit i = cont i) :
    DetTAt (spec := spec) w M p o 9 c3
      (SpqrInv w fp hp (m0 (pEp + 1) % 2 ^ 64) (m0 (pIdx + 1) % 2 ^ 32) N₁ N₂ pSfx (min ns 64)
        m0 q0 cont (N₁ + N₂ + min ns 64)) 9 B := by
  obtain ⟨hq3, hm3, hfp3, hhp3, hu5_3, hxA_3, hxF_3, hxD_3, hxE_3, hxS_3⟩ := hc3
  have hw1 : 1 ≤ w := by omega
  have hfw : Fits w w := Nat.lt_two_pow_self
  have hfw1 : Fits w (w - 1) := fits_mono hfw (Nat.sub_le _ _)
  have hfsh : Fits w (1 <<< (w - 1)) := shift_one_lt (by omega)
  have hfsh1 : Fits w ((1 <<< (w - 1)) - 1) := fits_mono hfsh (Nat.sub_le _ _)
  have hfmk : Fits w ((1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1)) := shift_mask_full_lt hw1
  refine detTAt_noMem_end hb ?_ ?_ rfl rfl rfl (by omega)
  · step_exec [spqrPro2b, hu5_3]
    exact ⟨fits_64 hw (by decide), hfw, hfw1, hfsh, hfsh1, hfmk, fits_64 hw (by decide), fits_64 hw (by decide)⟩
  · have hm4 : (execs (spqrPro2b w) c3).data.mem = Function.update m0 (hp + 1) 3 :=
      (execs_noStore (spqrPro2b w) c3 rfl).trans hm3
    simp only [SpqrInv, Nat.sub_self, Nat.add_zero, Nat.mul_one]
    refine ⟨le_rfl, (execs_queries _ _).trans hq3,
      (execs_avoidReg regFp _ c3 rfl).trans hfp3,
      (execs_avoidReg regHp _ c3 rfl).trans hhp3,
      by step_exec [spqrPro2b],
      by step_exec [spqrPro2b, hu5_3]; exact shift_mask_full hw1,
      by step_exec [spqrPro2b],
      (execs_avoidReg xD _ c3 rfl).trans hxD_3,
      by step_exec [spqrPro2b],
      (execs_avoidReg xE _ c3 rfl).trans hxE_3,
      by step_exec [spqrPro2b],
      by step_exec [spqrPro2b, hu5_3]; exact ⟨fun h => False.elim h, fun h => by omega⟩,
      fun x hx => by rw [hm4, Function.update_of_ne (by omega)],
      fun i hi => by
        unfold sb
        rw [hm4, Nat.div_eq_of_lt (by omega), Nat.add_zero, Function.update_self, Nat.mod_eq_of_lt (by omega)]
        exact hc0b i hi,
      by rw [hm4, Nat.div_eq_of_lt (by omega), Nat.add_zero, Function.update_self, Nat.mod_eq_of_lt (by omega)]; norm_num,
      by simp only [PhaseSt, show 0 < N₁ by omega, ite_true, pow_zero, Nat.div_one]
         exact ⟨(execs_avoidReg xF _ c3 rfl).trans hxF_3,
           (execs_avoidReg xA _ c3 rfl).trans hxA_3,
           (execs_avoidReg xS _ c3 rfl).trans hxS_3⟩⟩

private theorem spqrPro_at {dst o fp hp v v2 pEp pIdx pSfx N₁ N₂ ns f0 q0 B : Nat}
    {m0 : Nat → Nat} {cont : Nat → Bool} {c0 : RAMCfg numRegs}
    (hb : BlockAt p o (spqrPro dst w)) (hc0 : ProPre fp hp m0 q0 f0 c0) (hw : 64 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hpEp : m0 v = pEp) (hv2 : m0 (v + 1) = v2)
    (hpIdx : m0 v2 = pIdx) (hpSfx : m0 (v2 + 1) = pSfx) (hLsfx : m0 pSfx = 9 * ns + 1)
    (hN1 : 1 ≤ N₁) (_hN2 : 1 ≤ N₂) (hc0b : ∀ i, i < 9 → (3 : Nat).testBit i = cont i)
    (hfp : Fits w hp) (hfLsfx : Fits w (9 * ns + 1)) (hfh : Fits w (hp + 1))
    (h1 : fp + (dst + 1) ≤ hp ∧ v + 1 ≤ hp ∧ v2 + 1 ≤ hp ∧ pEp + 1 ≤ hp ∧ pIdx + 1 ≤ hp ∧ pSfx + 1 ≤ hp)
    (hBhp : hp + 1 < B) :
    DetTAt (spec := spec) w M p o 41 c0
      (SpqrInv w fp hp (m0 (pEp + 1) % 2 ^ 64) (m0 (pIdx + 1) % 2 ^ 32) N₁ N₂ pSfx (min ns 64)
        m0 q0 cont (N₁ + N₂ + min ns 64)) 41 B := by
  rw [show spqrPro dst w = spqrPro1a dst ++ (spqrPro1b ++ (spqrPro2a ++ spqrPro2b w)) from rfl] at hb
  obtain ⟨hb1a, hbr1⟩ := blkSplit (oB := o + 12) hb rfl
  obtain ⟨hb1b, hbr2⟩ := blkSplit (oB := o + 22) hbr1 rfl
  obtain ⟨hb2a, hb2b⟩ := blkSplit (oB := o + 32) hbr2 rfl
  exact detTAt_step (spqrPro_p1a hb1a hc0 hw hv hpEp hv2 hpIdx hfp ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩ hBhp) rfl fun _ hc1 =>
    detTAt_step (spqrPro_p1b hb1b hc1 hw hfp h1.2.2.1) rfl fun _ hc2 =>
      detTAt_step (spqrPro_p2a hb2a hc2 hw hpSfx hLsfx hfp hfLsfx hfh ⟨h1.2.2.1, h1.2.2.2.2.2⟩ hBhp) rfl fun _ hc3 =>
        spqrPro_p2b hb2b hc3 hw hN1 hc0b

private theorem wrTail_at {oW fp hp n₁ n₂ N₁ N₂ pSfx ns' q0 k g B : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c0 : RAMCfg numRegs} (hb : BlockAt p oW wrTail)
    (hPre : PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - (k + 1)) g c0)
    (hw : 64 ≤ w) (hk : k < N₁ + N₂ + ns') (hns64 : ns' ≤ 64) (hn₂ : n₂ < 2 ^ 32) (hg : g < 2 ^ 9)
    (hfd : Fits w (hp + 1 + 9 * (1 + (N₁ + N₂ + ns' - (k + 1))) / w + 1))
    (hfP : Fits w (9 * (1 + (N₁ + N₂ + ns' - k))))
    (hBwr : hp + 1 + 9 * (1 + (N₁ + N₂ + ns' - (k + 1))) / w + 1 < B)
    (hbits : ∀ t, t < 9 → g.testBit t = cont (9 * (1 + (N₁ + N₂ + ns' - (k + 1))) + t)) :
    DetTAt (spec := spec) w M p oW 19 c0 (SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k) 19 B := by
  set done := N₁ + N₂ + ns' - (k + 1); have hw0 : 0 < w := by omega
  obtain ⟨hbW, hbS⟩ := blkSplit (oB := oW + 14) hb rfl
  obtain ⟨hq0, hfp, hhp, hW0, hMk0, hB0, hD0, hP0, hE0, hu3, hlow, hcp, hinv, hph⟩ := hPre
  refine detTAt_step_detBT4 (wrCode_detBT4 (N := 1) hbW (hp + 1) (9 * (1 + done)) g B
    (by omega) hg hfd (fits_mono hfP (by omega)) hBwr le_rfl) ⟨hW0, hD0, hP0, hu3, hinv⟩ le_rfl
    (fun c1 ⟨hq1, hm1, hk1⟩ => ?_) rfl (by simp [wrCode]) (by omega)
  have hFlt : c0.data.regs xF ≤ n₂ + 2 := by unfold PhaseSt at hph; split_ifs at hph <;> omega
  have hP1 := (hk1 xP (by decide)).trans hP0
  have hE1 := (hk1 xE (by decide)).trans hE0
  have hF1 := hk1 xF (by decide); have hS1 := hk1 xS (by decide)
  refine detTAt_noMem_end hbS ?_ ?_ rfl (by simp [wrCode, wrStep]) (by simp [wrCode]) (by simp [wrCode])
  · step_exec [wrStep, hP1, hE1, hF1, hS1]
    exact ⟨fits_64 hw (by decide), fits_mono hfP (by omega), fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide)⟩
  · have hm : (execs wrStep c1).data.mem = memW w c0.data.mem (hp + 1) (9 * (1 + done)) g :=
      (execs_noStore wrStep c1 rfl).trans hm1
    have hreg (r : Fin numRegs) (hr : r.val < 11 := by decide) (hallow : r ∉ [u5, xP, u1, u4] := by decide) :
        (execs wrStep c1).data.regs r = c0.data.regs r :=
      (execs_onlyWrites [u5, xP, u1, u4] wrStep c1 rfl r hallow).trans (hk1 r hr)
    simp only [SpqrInv]; rw [show N₁ + N₂ + ns' - k = done + 1 by omega]
    exact ⟨by omega, (execs_queries _ _).trans (hq1.trans hq0),
      (hreg regFp).trans hfp, (hreg regHp).trans hhp, (hreg xW).trans hW0, (hreg xMask).trans hMk0,
      (hreg xB).trans hB0, (hreg xD).trans hD0,
      by step_exec [wrStep, hP1]; omega,
      (hreg xE).trans hE0,
      by step_exec [wrStep],
      by step_exec [wrStep, hE1, hF1, hS1]; unfold PhaseSt at hph; split_ifs at hph <;> obtain ⟨hF', -, hS'⟩ := hph <;> omega,
      fun x hx => by have := Nat.zero_le (9 * (1 + done) / w); rw [hm, memW_other (w := w) c0.data.mem (hp + 1) (9 * (1 + done)) g x (by omega) (by omega)]; exact hlow x hx,
      fun i hi => by
        rw [hm]; by_cases hiP : i < 9 * (1 + done)
        · rw [sb_memW_lt hw0 _ _ _ _ _ hiP]; exact hcp i hiP
        · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * (1 + done) + t := ⟨i - 9 * (1 + done), by omega⟩
          rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv]; exact hbits t (by omega),
      by rw [hm, show 9 * (1 + (done + 1)) = 9 * (1 + done) + 9 by omega]; exact memW_inv hw0 _ _ _ _ 9 (by omega) hg hinv,
      by unfold PhaseSt at hph ⊢; rw [hreg xF, hreg xA, hreg xS]; exact hph⟩

private theorem sfxArm_at {o fp hp n₁ n₂ N₁ N₂ pSfx ns' q0 done B : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c0 : RAMCfg numRegs} (hb : BlockAt p o sfxArm)
    (hc0 : SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c0)
    (hw : 64 ≤ w) (hd : N₁ + N₂ ≤ done) (hdK : done < N₁ + N₂ + ns') (hns64 : ns' ≤ 64)
    (hsrc0 : pSfx + 1 + 9 * (done - N₁ - N₂) / w + 1 ≤ hp) (hfp : Fits w hp) (hBhp : hp < B) :
    let j := done - N₁ - N₂
    let g := rdVal w (m0 (pSfx + 1 + 9 * j / w)) (m0 (pSfx + 1 + 9 * j / w + 1)) (9 * j % w) 9
    DetTAt (spec := spec) w M p o 21 c0 (PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g) 21 B := by
  intro j g; have hsrcj : pSfx + 1 + 9 * j / w + 1 ≤ hp := hsrc0
  obtain ⟨hbR, hbA⟩ := blkSplit (oB := o + 19) hb rfl
  have ⟨_, _, _, _, hW0, hMk0, hB0, _, _, _, _, _, hlow0, _, _, hph0⟩ := hc0
  rw [show N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done by omega] at hph0
  simp only [PhaseSt, show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega, ite_false] at hph0
  refine detTAt_step_detBT4 (rdCode_detBT4 (N := 9) hbR (pSfx + 1) (9 * j) B (by omega)
    (fits_mono hfp (by omega)) (fits_64 hw (by omega)) (by omega) le_rfl)
    ⟨hW0, hMk0, hph0.2.1, hph0.2.2, hB0⟩ le_rfl (fun c1 ⟨hq1, hm1, hk1, hu3⟩ => ?_) rfl (by simp [rdCode]) (by omega)
  have hS1 := (hk1 xS (by decide)).trans hph0.2.2
  refine detTAt_noMem_end hbA ?_ ?_ rfl (by simp [rdCode]) (by simp [rdCode]) (by simp [rdCode])
  · step_exec [hS1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩
  · exact preWr_of_inv hc0 (by omega) ((execs_queries _ _).trans hq1) ((execs_noStore _ c1 rfl).trans hm1)
      (fun r hr => (execs_avoidRegs baseRegs _ c1 rfl r hr).trans (hk1 r (baseRegs_lt r hr)))
      ((execs_avoidReg u3 _ c1 rfl).trans (by rw [hu3, hlow0 _ (by omega), hlow0 _ (by omega)]))
      (by simp only [PhaseSt, show ¬ done + 1 < N₁ by omega, show ¬ done + 1 < N₁ + N₂ by omega, ite_false]
          exact ⟨(execs_avoidReg xF _ c1 rfl).trans ((hk1 xF (by decide)).trans hph0.1),
            (execs_avoidReg xA _ c1 rfl).trans ((hk1 xA (by decide)).trans hph0.2.1),
            by step_exec [hS1]; omega⟩)

private theorem varArm_at {o fp hp n₁ n₂ N₁ N₂ pSfx ns' q0 done B : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c0 : RAMCfg numRegs} (hb : BlockAt p o (varArm o))
    (hc0 : SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (N₁ + N₂ + ns' - done) c0)
    (hw : 64 ≤ w) (hd : done < N₁ + N₂) (hN2 : 1 ≤ N₂) (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 32)
    (h10 : n₁ / 128 ^ (N₁ - 1) < 128) (h1S : ∀ i, i + 1 < N₁ → 128 ≤ n₁ / 128 ^ i)
    (h20 : n₂ / 128 ^ (N₂ - 1) < 128) (h2S : ∀ i, i + 1 < N₂ → 128 ≤ n₂ / 128 ^ i) :
    let g := if done < N₁ then 2 * vbyte n₁ done + 1 else 2 * vbyte n₂ (done - N₁) + 1
    DetTAt (spec := spec) w M p o 17 c0 (PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g) 17 B := by
  intro g; obtain ⟨hbPM, hbPost⟩ := blkSplit (oB := o + 15) hb rfl; obtain ⟨hbPre, hbMid⟩ := blkSplit (oB := o + 4) hbPM rfl
  obtain ⟨hbrM, hbCont, hjM, hbLast⟩ := iteParts hbMid
  obtain ⟨hbrL, hbP0, hjL, hbP1⟩ := iteParts (hbLast : BlockAt p (o + 7) (iteCode (.eq xF u5) p0End p1End (o + 7)))
  have hu40 : c0.data.regs u4 = 0 := hc0.2.2.2.2.2.2.2.2.2.2.1
  have hph0 : PhaseSt n₁ n₂ N₁ N₂ pSfx done c0 := by
    have h := hc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rwa [show N₁ + N₂ + ns' - (N₁ + N₂ + ns' - done) = done by omega] at h
  set v := if done < N₁ then n₁ / 128 ^ done else n₂ / 128 ^ (done - N₁)
  set f0 := if done < N₁ then n₂ + 2 else 1; set bval := if done < N₁ then vbyte n₁ done else vbyte n₂ (done - N₁)
  have ⟨hF0, hA0, hS0⟩ : c0.data.regs xF = f0 ∧ c0.data.regs xA = v ∧ c0.data.regs xS = pSfx + 1 := by
    simp only [PhaseSt, hd, ite_true] at hph0; dsimp only [f0, v]; split_ifs at hph0 ⊢ <;> exact hph0
  have hvlt : v < 2 ^ 64 := by dsimp only [v]; split_ifs <;> exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hbval_lt : bval < 256 := by dsimp only [bval]; split_ifs <;> exact vbyte_lt _ _
  refine detTAt_noMem (la := 4) hbPre ?_ ?_ rfl rfl rfl (by omega) (by omega)
  · step_exec [varPre, hA0]
    exact ⟨fits_64 hw (by decide), fits_64 hw (by decide),
      fits_64 hw (by have := Nat.mod_lt v (by decide : 0 < 128); omega),
      fits_64 hw (by have := Nat.div_le_self v 128; omega)⟩
  · set c1 := execs varPre c0
    have h1q : c1.queries = c0.queries := execs_queries _ _
    have hm1 : c1.data.mem = c0.data.mem := execs_noStore varPre c0 rfl
    have h1u1 : c1.data.regs u1 = 128 := by step_exec [c1, varPre]
    have h1u5 : c1.data.regs u5 = 1 := by step_exec [c1, varPre]
    have h1u3 : c1.data.regs u3 = v % 128 := by step_exec [c1, varPre, hA0]
    have h1A : c1.data.regs xA = v / 128 := by step_exec [c1, varPre, hA0]
    have h1u4 : c1.data.regs u4 = 0 := (execs_avoidReg u4 varPre c0 rfl).trans hu40
    have h1F : c1.data.regs xF = f0 := (execs_avoidReg xF varPre c0 rfl).trans hF0
    have h1xS : c1.data.regs xS = pSfx + 1 := (execs_avoidReg xS varPre c0 rfl).trans hS0
    have hk1B : ∀ r ∈ baseRegs, c1.data.regs r = c0.data.regs r := execs_avoidRegs baseRegs varPre c0 rfl
    have finish {oP LP TP : Nat} (c2 : RAMCfg numRegs) (hq2 : c2.queries = c1.queries) (hm2 : c2.data.mem = c1.data.mem)
        (hk2 : ∀ r ∈ baseRegs, c2.data.regs r = c1.data.regs r) (hu3 : c2.data.regs u3 = bval) (hu5 : c2.data.regs u5 = 1)
        (hph : PhaseSt n₁ n₂ N₁ N₂ pSfx (done + 1) c2) (hoP : oP = o + 15 := by omega) (hLP : LP = 2 := by omega) (hTP : 2 ≤ TP := by omega) :
        DetTAt (spec := spec) w M p oP LP c2 (PreWr w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont done g) TP B := by
      refine detTAt_noMem_end hbPost ?_ ?_ rfl (by simp [varPost, hLP]) hoP.symm (by omega)
      · step_exec [varPost, hu3, hu5]; exact ⟨fits_64 hw (by omega), fits_64 hw (by omega)⟩
      · exact preWr_of_inv hc0 (by omega) ((execs_queries _ _).trans (hq2.trans h1q))
          ((execs_noStore varPost c2 rfl).trans (hm2.trans hm1))
          (fun r hr => (execs_avoidRegs baseRegs varPost c2 rfl r hr).trans ((hk2 r hr).trans (hk1B r hr)))
          (by step_exec [varPost, hu3, hu5]; dsimp only [bval, g]; split_ifs <;> omega)
          (by unfold PhaseSt at hph ⊢
              rw [execs_avoidReg xF varPost c2 rfl, execs_avoidReg xA varPost c2 rfl, execs_avoidReg xS varPost c2 rfl]
              exact hph)
    by_cases hvz : v / 128 = 0
    · have hbval_eq : v % 128 = bval := by
        dsimp only [v, bval] at hvz ⊢; split_ifs with h1 <;> (simp only [h1, ↓reduceIte] at hvz; unfold vbyte; rw [div_pow_succ, hvz]; omega)
      refine detTAt_rawIte_true_seq (lIte := 11) (tT := 6) hbrM hjM (by simp [condHolds, h1A, h1u4, hvz]) ?_ rfl (by omega) (by omega)
      by_cases hd1 : done < N₁
      · have hdN1 : done + 1 = N₁ := by
          by_contra hne; have := h1S done (by omega); dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz; omega
        have h1F' : c1.data.regs xF = n₂ + 2 := by simpa [f0, hd1] using h1F
        refine detTAt_rawIte_false hbrL hjL (by simp [condHolds, goto, h1F', h1u5])
          (detTAt_noMem_end hbP0 ?_ (finish (goto (execs p0End _) _) (execs_queries _ _) (execs_noStore p0End _ rfl)
            (execs_avoidRegs baseRegs p0End _ rfl)
            ((execs_avoidReg u3 p0End _ rfl).trans (h1u3.trans hbval_eq))
            ((execs_avoidReg u5 p0End _ rfl).trans h1u5)
            (by simp only [PhaseSt, goto, hdN1, Nat.lt_irrefl, show N₁ < N₁ + N₂ by omega, Nat.sub_self, pow_zero, Nat.div_one, ite_true, ite_false]
                exact ⟨by step_exec [p0End, h1u5], by step_exec [p0End, h1F']; omega,
                  (execs_avoidReg xS p0End _ rfl).trans h1xS⟩)) rfl rfl rfl (by decide)) rfl (by omega)
        step_exec [p0End, h1F']; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩
      · have hdN2 : done + 1 = N₁ + N₂ := by
          by_contra hne; have := h2S (done - N₁) (by omega); dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz; omega
        have h1F' : c1.data.regs xF = 1 := by simpa [f0, hd1] using h1F
        refine detTAt_rawIte_true hbrL hjL (by simp [condHolds, goto, h1F', h1u5])
          (detTAt_noMem_end hbP1 ?_ (finish (execs p1End _) (execs_queries _ _) (execs_noStore p1End _ rfl)
            (execs_avoidRegs baseRegs p1End _ rfl)
            ((execs_avoidReg u3 p1End _ rfl).trans (h1u3.trans hbval_eq))
            ((execs_avoidReg u5 p1End _ rfl).trans h1u5)
            (by simp only [PhaseSt, hdN2, show ¬ N₁ + N₂ < N₁ by omega, Nat.lt_irrefl, ite_false]
                exact ⟨by step_exec [p1End], by step_exec [p1End, h1xS], by step_exec [p1End]; omega⟩))
            rfl rfl rfl (by decide)) rfl (by omega)
        step_exec [p1End]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide)⟩
    · have hbval_eq : v % 128 + 128 = bval := by
        have h1_eq : 1 - (1 - v / 128) = 1 := by omega
        dsimp only [v, bval] at h1_eq ⊢; split_ifs with h1 <;> (simp only [h1, ↓reduceIte] at h1_eq; unfold vbyte; rw [div_pow_succ, h1_eq])
      refine detTAt_rawIte_false_seq (lIte := 11) (tE := 1) hbrM hjM (by simp [condHolds, h1A, h1u4, hvz])
        (detTAt_noMem_end hbCont ?_ (finish (goto (execs [.bin .add u3 u3 u1] _) _) (execs_queries _ _) (execs_noStore _ _ rfl)
          (execs_avoidRegs baseRegs _ _ rfl)
          (by step_exec [h1u3, h1u1, hbval_eq])
          ((execs_avoidReg u5 _ _ rfl).trans h1u5) (by
            have hF2 : (execs [.bin .add u3 u3 u1] (goto c1 (o + 5))).data.regs xF = f0 :=
              (execs_avoidReg xF _ _ rfl).trans h1F
            have hA2 : (execs [.bin .add u3 u3 u1] (goto c1 (o + 5))).data.regs xA = v / 128 :=
              (execs_avoidReg xA _ _ rfl).trans h1A
            have hS2 : (execs [.bin .add u3 u3 u1] (goto c1 (o + 5))).data.regs xS = pSfx + 1 :=
              (execs_avoidReg xS _ _ rfl).trans h1xS
            by_cases hd1 : done < N₁
            · have hd1' : done + 1 < N₁ := by
                by_contra hge; dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz
                rw [show done = N₁ - 1 by omega] at hvz; exact hvz (Nat.div_eq_of_lt h10)
              simp only [PhaseSt, goto, hd1', ite_true]
              exact ⟨hF2.trans (by simp [f0, hd1]),
                hA2.trans (by dsimp only [v]; simp only [hd1, ↓reduceIte]; rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]), hS2⟩
            · have hd2' : done + 1 < N₁ + N₂ := by
                by_contra hge; dsimp only [v] at hvz; simp only [hd1, ↓reduceIte] at hvz
                rw [show done - N₁ = N₂ - 1 by omega] at hvz; exact hvz (Nat.div_eq_of_lt h20)
              simp only [PhaseSt, goto, show ¬ done + 1 < N₁ by omega, hd2', ite_true, ite_false]
              exact ⟨hF2.trans (by simp [f0, hd1]),
                hA2.trans (by dsimp only [v]; simp only [hd1, ↓reduceIte]; rw [show done + 1 - N₁ = done - N₁ + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]),
                hS2⟩)) rfl rfl rfl (by decide)) rfl (by omega) (by omega)
      step_exec [h1u3, h1u1, hbval_eq]; exact fits_64 hw (by omega)

private theorem spqrBody_at {oB fp hp n₁ n₂ N₁ N₂ pSfx ns' q0 k B : Nat} {m0 : Nat → Nat}
    {cont : Nat → Bool} {c0 : RAMCfg numRegs} (hb : BlockAt p oB (spqrBody oB))
    (hc0 : SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (k + 1) c0)
    (hw : 64 ≤ w) (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂) (hN1_10 : N₁ ≤ 10) (hN2_10 : N₂ ≤ 10)
    (hns64 : ns' ≤ 64) (hn₁ : n₁ < 2 ^ 64) (hn₂ : n₂ < 2 ^ 32)
    (h10 : n₁ / 128 ^ (N₁ - 1) < 128) (h1S : ∀ i, i + 1 < N₁ → 128 ≤ n₁ / 128 ^ i)
    (h20 : n₂ / 128 ^ (N₂ - 1) < 128) (h2S : ∀ i, i + 1 < N₂ → 128 ≤ n₂ / 128 ^ i)
    (hsrc : ∀ j, j < ns' → pSfx + 1 + 9 * j / w + 1 ≤ hp)
    (hfh : Fits w (hp + 1 + 9 * (1 + (N₁ + N₂ + ns')) / w + 1))
    (hBwr : hp + 1 + 9 * (1 + (N₁ + N₂ + ns')) / w + 1 < B)
    (hc1 : ∀ j, j < N₁ → ∀ t, t < 9 → (2 * vbyte n₁ j + 1).testBit t = cont (9 * (1 + j) + t))
    (hc2 : ∀ j, j < N₂ → ∀ t, t < 9 → (2 * vbyte n₂ j + 1).testBit t = cont (9 * (1 + N₁ + j) + t))
    (hc3 : ∀ j, j < ns' → ∀ t, t < 9 → sb w m0 (pSfx + 1) (9 * j + t) = cont (9 * (1 + N₁ + N₂ + j) + t)) :
    DetTAt (spec := spec) w M p oB 59 c0 (SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont k) 45 B := by
  obtain ⟨hbD, hbW⟩ := blkSplit (oB := oB + 40) (hb : BlockAt p oB _) rfl
  obtain ⟨hbr, hbSfx, hj, hbVar⟩ := iteParts hbD
  have hk : k < N₁ + N₂ + ns' := by have := hc0.1; omega
  set K := N₁ + N₂ + ns'; set done := K - (k + 1)
  have hk_eq : K - done = k + 1 := by omega
  have hw0 : 0 < w := by omega
  have hzK := Nat.zero_le (9 * (1 + K) / w)
  have hfp : Fits w hp := fits_mono hfh (by omega)
  have hdiv : 9 * (1 + done) / w ≤ 9 * (1 + K) / w := Nat.div_le_div_right (by omega)
  have hfd : Fits w (hp + 1 + 9 * (1 + done) / w + 1) := fits_mono hfh (by omega)
  have hfP : Fits w (9 * (1 + (K - k))) := fits_64 hw (by omega)
  have hu4 := hc0.2.2.2.2.2.2.2.2.2.2.1; have hph : PhaseSt n₁ n₂ N₁ N₂ pSfx done c0 := hc0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hc0g : ∀ pc', SpqrInv w fp hp n₁ n₂ N₁ N₂ pSfx ns' m0 q0 cont (K - done) (goto c0 pc') :=
    fun _ => by rw [hk_eq]; simpa [SpqrInv, PhaseSt] using hc0
  have hlenD : sfxArm.length + 2 + (varArm (oB + 23)).length = 40 := rfl
  by_cases hd : done < N₁ + N₂
  · set g := if done < N₁ then 2 * vbyte n₁ done + 1 else 2 * vbyte n₂ (done - N₁) + 1
    have hg9 : g < 2 ^ 9 := by dsimp only [g]; split_ifs <;> exact frame_lt _ (vbyte_lt _ _)
    have hFpos : 0 < c0.data.regs xF := by simp only [PhaseSt] at hph; split_ifs at hph <;> omega
    refine detTAt_rawIte_true_seq (lIte := 40) (tT := 17) hbr hj (by simp [condHolds, hu4, hFpos])
      (detTAt_step_end (varArm_at (spec := spec) (M := M) (o := oB + 23) (B := B) hbVar (hc0g _)
        hw hd hN2 hn₁ hn₂ h10 h1S h20 h2S) rfl
        (fun c1 h1 => detTAt_reidx (wrTail_at hbW h1 hw hk hns64 hn₂ hg9 hfd hfP
          (show hp + 1 + 9 * (1 + done) / w + 1 < B by omega) fun t ht => by
          split_ifs with h1'
          · exact hc1 done h1' t ht
          · rw [show 1 + done = 1 + N₁ + (done - N₁) by omega]; exact hc2 (done - N₁) (by omega) t ht)
          rfl (by omega) (by omega)) le_rfl) hlenD (by omega) (by omega)
  · set j := done - N₁ - N₂; have hjlt : j < ns' := by omega
    have hF0 : c0.data.regs xF = 0 := by
      simp only [PhaseSt, show ¬ done < N₁ by omega, show ¬ done < N₁ + N₂ by omega, ite_false] at hph; exact hph.1
    refine detTAt_rawIte_false_seq (lIte := 40) (tE := 21) hbr hj (by simp [condHolds, hu4, hF0])
      (detTAt_step_end (sfxArm_at (spec := spec) (M := M) (B := B) hbSfx (hc0g _) hw (by omega)
        (by omega) hns64 (hsrc j hjlt) hfp (by omega)) rfl
        (fun c1 h1 => detTAt_reidx (wrTail_at hbW (by simpa [PreWr, PhaseSt] using h1) hw hk hns64 hn₂
          (rdVal_lt _ _ _ 9 (by omega)) hfd hfP (show hp + 1 + 9 * (1 + done) / w + 1 < B by omega) fun t ht => by
            rw [rdVal_sb hw0 m0 (pSfx + 1) (9 * j) 9 t (by omega) ht,
              show 1 + done = 1 + N₁ + N₂ + j by omega]
            exact hc3 j hjlt t ht) rfl (by omega) (by omega)) le_rfl) hlenD (by omega) (by omega)

/-- Unified `DetTB` for `spqrFin`: delivers both `DetB` and `BlockExitsTouched` in one pass. -/
theorem spqr_detTB (dst o : Nat) (hb : BlockAt p o (spqrFin w dst o))
    (fp hp hb0 v v2 pEp pIdx pSfx : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (ep : BitVec 64) (idx : BitVec 32) (bs₁ bs₂ sfx : List (BitVec 8))
    (hw : 64 ≤ w) (hv : m0 (fp + (dst + 1)) = v) (hv2 : m0 (v + 1) = v2)
    (hpEp : m0 v = pEp) (hpIdx : m0 v2 = pIdx) (hpSfx : m0 (v2 + 1) = pSfx)
    (hvp : v + 2 ≤ hp) (hv2p : v2 + 2 ≤ hp) (hEpP : pEp + 2 ≤ hp) (hIdxP : pIdx + 2 ≤ hp)
    (hrEp : ep.toNat = m0 (pEp + 1) % 2 ^ 64) (hrIdx : idx.toNat = m0 (pIdx + 1) % 2 ^ 32)
    (hbSfx : BlobAt w m0 hb0 hp pSfx (BitCodec.encode sfx))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfSfx : Fits w (9 * sfx.length + 1)) (hfit : Fits w (hp + spqrExtra))
    (hN1 : 1 ≤ bs₁.length ∧ bs₁.length ≤ 10)
    (hb1 : ∀ j (hj : j < bs₁.length), (bs₁[j]'hj).toNat = vbyte ep.toNat j)
    (h10 : ep.toNat / 128 ^ (bs₁.length - 1) < 128)
    (h1S : ∀ i, i + 1 < bs₁.length → 128 ≤ ep.toNat / 128 ^ i)
    (hN2 : 1 ≤ bs₂.length ∧ bs₂.length ≤ 10)
    (hb2 : ∀ j (hj : j < bs₂.length), (bs₂[j]'hj).toNat = vbyte idx.toNat j)
    (h20 : idx.toNat / 128 ^ (bs₂.length - 1) < 128)
    (h2S : ∀ i, i + 1 < bs₂.length → 128 ≤ idx.toNat / 128 ^ i) :
    let out := (1#8 : BitVec 8) :: (bs₁ ++ bs₂ ++ sfx.take 64)
    DetTB (spec := spec) w M p o 111 (ProPre fp hp m0 q0 f0)
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      spqrExtra (fun _ => hp + spqrExtra) := by
  intro out; have hw0 : 0 < w := by omega
  obtain ⟨hLsfx, _, hsfxH⟩ := blob_facts hw0 hbSfx
  set N₁ := bs₁.length; set N₂ := bs₂.length; set ns := sfx.length
  set ns' := min ns 64; set K := N₁ + N₂ + ns'
  have hzSfx := Nat.zero_le (9 * ns / w); have hzK := Nat.zero_le (9 * (1 + K) / w)
  have hout_len : out.length = 1 + K := by simp [out, List.length_take, Nat.min_comm]; omega
  have hns64 : ns' ≤ 64 := Nat.min_le_right _ _; have hK84 : K ≤ 84 := by omega
  have hfp : Fits w hp := fits_mono hfit (by unfold spqrExtra; omega)
  have hdK : 9 * (1 + (N₁ + N₂ + ns')) / w ≤ 766 := le_trans (Nat.div_le_self _ _) (by omega)
  have h99 : (true :: BitCodec.encode (1#8 : BitVec 8)).length = 9 := by simp [BitCodec.encode]
  have hfl_out : fl out = (true :: BitCodec.encode (1#8 : BitVec 8)) ++ fl bs₁ ++ fl bs₂ ++ fl (sfx.take 64) := by
    simp only [out, fl_cons, fl_append, List.append_assoc]
  have hc0 : ∀ i, i < 9 → (3 : Nat).testBit i = (BitCodec.encode out).getD i false := fun i hi => by
    rw [enc_gD_fl out (by rw [hout_len]; omega), hfl_out, List.append_assoc, List.append_assoc,
      gD_app_l (by rw [h99]; exact hi), byte1_testBit i hi]
  have hc1 : ∀ j, j < N₁ → ∀ t, t < 9 →
      (2 * vbyte ep.toNat j + 1).testBit t = (BitCodec.encode out).getD (9 * (1 + j) + t) false :=
    fun j hj t ht => by
      rw [vB_testBit_frame _ _ _ ht, ← fl_vbyte_getD bs₁ ep.toNat hb1 (9 * j + t) (by omega),
        enc_gD_fl out (by rw [hout_len]; omega), hfl_out, List.append_assoc, List.append_assoc,
        gD_app_r (by rw [h99]; omega), h99, gD_app_l (by rw [fl_length]; omega),
        show 9 * (1 + j) + t - 9 = 9 * j + t by omega]
  have hc2 : ∀ j, j < N₂ → ∀ t, t < 9 →
      (2 * vbyte idx.toNat j + 1).testBit t = (BitCodec.encode out).getD (9 * (1 + N₁ + j) + t) false :=
    fun j hj t ht => by
      rw [vB_testBit_frame _ _ _ ht, ← fl_vbyte_getD bs₂ idx.toNat hb2 (9 * j + t) (by omega),
        enc_gD_fl out (by rw [hout_len]; omega), hfl_out, List.append_assoc,
        gD_app_r (by rw [List.length_append, h99, fl_length]; omega), List.length_append, h99,
        fl_length, gD_app_l (by rw [fl_length]; omega), show 9 * (1 + N₁ + j) + t - (9 + 9 * N₁) = 9 * j + t by omega]
  have hc3 : ∀ j, j < ns' → ∀ t, t < 9 →
      sb w m0 (pSfx + 1) (9 * j + t) = (BitCodec.encode out).getD (9 * (1 + N₁ + N₂ + j) + t) false :=
    fun j hj t ht => by
      have := Nat.min_le_left ns 64
      rw [sb_blob_fl hw0 hbSfx _ (by omega), enc_gD_fl out (by rw [hout_len]; omega), hfl_out,
        gD_app_r (by rw [List.length_append, List.length_append, h99, fl_length, fl_length]; omega),
        List.length_append, List.length_append, h99, fl_length, fl_length,
        show 9 * (1 + N₁ + N₂ + j) + t - (9 + 9 * N₁ + 9 * N₂) = 9 * j + t by omega, fl_take, gD_take (by omega)]
  obtain ⟨hbPL, hbC⟩ := blkSplit (oB := o + 102) (hb : BlockAt p o _) rfl
  obtain ⟨hbP, hbL⟩ := blkSplit (oB := o + 41) hbPL rfl
  obtain ⟨hbr, hbody, hj⟩ := loopParts 59 hbL rfl
  rw [hout_len]
  refine detTAt_intro fun c0 hPre0 => ?_
  have hPro := spqrPro_at (spec := spec) (M := M) (B := hp + spqrExtra) hbP hPre0 hw hv hpEp hv2
    hpIdx hpSfx hLsfx hN1.1 hN2.1 hc0 hfp hfSfx (fits_mono hfit (by unfold spqrExtra; omega))
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by unfold spqrExtra; omega)
  rw [← hrEp, ← hrIdx] at hPro
  exact detTAt_step hPro rfl (fun c1 h1 =>
    detTAt_while (.eq u1 u4)
      (SpqrInv w fp hp ep.toNat idx.toNat N₁ N₂ pSfx ns' m0 q0 (fun i => (BitCodec.encode out).getD i false))
      (fun k => k) (fun k => 47 * k + 1) hbr hj (fun _ _ _ h => by simpa [SpqrInv, PhaseSt] using h) K h1
      (fun k hk => ⟨by omega, fun _ _ hc => by
        subst hk; simp [condHolds, hc.2.2.2.2.2.2.2.2.2.2.1, (hc.2.2.2.2.2.2.2.2.2.2.2.1).2 rfl]⟩)
      (fun k hk => ⟨fun _ _ hc => by
          have hu1 : _ ≠ 0 := fun h0 => by have := (hc.2.2.2.2.2.2.2.2.2.2.2.1).1 h0; omega
          simp [condHolds, hu1, hc.2.2.2.2.2.2.2.2.2.2.1],
        k - 1, 45, by omega, by omega, fun c hc =>
          spqrBody_at (spec := spec) (M := M) (B := hp + spqrExtra) hbody
            (by rwa [show k - 1 + 1 = k by omega]) hw hN1.1 hN2.1 hN1.2 hN2.2 hns64 ep.isLt idx.isLt
            h10 h1S h20 h2S (fun j hj => by
              have := Nat.min_le_left ns 64
              have := Nat.div_le_div_right (c := w) (show 9 * j ≤ 9 * ns by omega); omega)
            (fits_mono hfit (by unfold spqrExtra; omega)) (by unfold spqrExtra; omega) hc1 hc2 hc3⟩)
      (fun k c2 hk h2 => by
        obtain ⟨_, hq, hF, hH, hW', _, _, hD', hP', _, _, _, hlow, hcp, hinv, _⟩ := hk ▸ h2
        simp only [Nat.sub_zero] at hP' hcp hinv
        have hL : (BitCodec.encode out).length = 9 * (1 + (N₁ + N₂ + ns')) + 1 := by rw [enc_len, hout_len]
        refine detTAt_straight_end hbC ?_ ?_ ?_ (by simp [spqrClose]) rfl (by unfold spqrExtra; omega)
        · step_exec [spqrClose, hF, hH, hW', hD', hP']
          exact ⟨fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by omega),
            fits_mono hfp (by omega), fits_mono hfp (by omega),
            fits_mono hfit (by unfold spqrExtra; omega), fits_mono hfit (by unfold spqrExtra; omega)⟩
        · step_exec [spqrClose, hF, hH]; unfold spqrExtra; omega
        · have hm3 : (execs (spqrClose dst) c2).data.mem =
              Function.update (Function.update c2.data.mem hp (9 * (1 + K) + 1)) (fp + dst) hp := by
            change (execs (spqrClose dst) c2).data.mem = _
            step_exec [spqrClose, hF, hH, hP']; rfl
          exact ⟨(execs_queries _ _).trans hq,
            (execs_avoidReg regFp (spqrClose dst) c2 rfl).trans hF,
            by step_exec [spqrClose, hW', hD', hP']; rw [wordsFor_eq hw0 (by omega), Nat.add_sub_cancel]; dsimp only [K]; omega,
            fun x hx hne => by rw [hm3, Function.update_of_ne hne, Function.update_of_ne (by omega)]; exact hlow x (by omega),
            by rw [hm3, Function.update_self],
            ⟨by rw [hm3, hL, Function.update_of_ne (by omega), Function.update_self], hhb, by rw [hL], by
              rw [unpackWords_eq_iff_sb hw0]; intro i hi
              have hsbm : sb w (execs (spqrClose dst) c2).data.mem (hp + 1) i = sb w c2.data.mem (hp + 1) i := by
                unfold sb; have := Nat.zero_le (i / w); rw [hm3, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              rw [hsbm, show (BitCodec.encode out)[i] = (BitCodec.encode out).getD i false by simp [List.getD, List.getElem?_eq_getElem hi]]
              rw [hL] at hi; by_cases hiP : i < 9 * (1 + (N₁ + N₂ + ns'))
              · exact hcp i hiP
              · rw [show i = 9 * (1 + (N₁ + N₂ + ns')) by omega, show (BitCodec.encode out).getD (9 * (1 + (N₁ + N₂ + ns'))) false = false by
                  have := enc_gD_last out; rwa [hout_len] at this]
                exact testBit_false_of_lt_pow hinv le_rfl⟩⟩)
      (by omega) (by unfold spqrExtra; omega)) (by omega) (by unfold spqrExtra; omega)

end Blocks

/-! ## 4. Shared `O(n)` Simplifying Word-RAM Symbolic Executor (`symExecC`, `csym_run`, `detTAt_csym*`) -/

section CleanSymExec

@[expose] def simpBinC {r : Nat} : RAMBinOp → SymExpr r → SymExpr r → SymExpr r
  | .add, .bin .add x (.const k₁), .const k₂ => .bin .add x (.const (k₁ + k₂))
  | .sub, .bin .sub x (.const k₁), .const k₂ => .bin .sub x (.const (k₁ + k₂))
  | op, a, b => .bin op a b

theorem simpBinC_eval {r : Nat} (d : RAMData r) (op : RAMBinOp) (a b : SymExpr r) :
    (simpBinC op a b).eval d = op.eval (a.eval d) (b.eval d) := by
  fun_cases simpBinC op a b
  · simp only [SymExpr.eval, RAMBinOp.eval, Nat.add_assoc]
  · simp only [SymExpr.eval, RAMBinOp.eval, Nat.sub_sub]
  · rfl

@[expose] def splitSignedOff {r : Nat} : SymExpr r → Option (SymExpr r) × Bool × Nat
  | .const k => (none, false, k)
  | .bin .add x (.const k) => (some x, false, k)
  | .bin .sub x (.const k) => (some x, true, k)
  | e => (some e, false, 0)

@[expose] def SepBases {r : Nat} (sep : List (Fin r × Fin r)) (d : RAMData r) : Prop :=
  ∀ p ∈ sep, d.regs p.1 + 128 ≤ d.regs p.2

theorem sepBases_nil {r : Nat} (d : RAMData r) : SepBases [] d := fun _ h => by cases h

theorem sepBases_one {r : Nat} {d : RAMData r} {a b : Fin r}
    (h : d.regs a + 128 ≤ d.regs b) : SepBases [(a, b)] d := fun p hp => by
  simp only [List.mem_singleton] at hp; subst hp; exact h

theorem sepBases_two {r : Nat} {d : RAMData r} {a b c e : Fin r}
    (h1 : d.regs a + 128 ≤ d.regs b) (h2 : d.regs c + 128 ≤ d.regs e) :
    SepBases [(a, b), (c, e)] d := fun p hp => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

@[expose] def isSepPair {r : Nat} (sep : List (Fin r × Fin r)) (lo hi : SymExpr r)
    (negLo : Bool) (kLo : Nat) (negHi : Bool) : Bool :=
  match lo, hi, negHi with
  | .initReg rLo, .initReg rHi, false =>
    sep.any (fun p => p.1 == rLo && p.2 == rHi) && (negLo || decide (kLo < 128))
  | _, _, _ => false

private theorem isSepPair_sound {r : Nat} {sep : List (Fin r × Fin r)} {d : RAMData r}
    (hSep : SepBases sep d) {lo hi : SymExpr r} {negLo negHi : Bool} {kLo kHi : Nat}
    (h : isSepPair sep lo hi negLo kLo negHi = true) :
    (if negLo then lo.eval d - kLo else lo.eval d + kLo) <
      (if negHi then hi.eval d - kHi else hi.eval d + kHi) := by
  cases lo <;> cases hi <;> cases negHi <;> simp [isSepPair] at h
  have hle := hSep _ h.1; dsimp only at hle
  cases negLo <;> simp [SymExpr.eval] at h ⊢ <;> omega

@[expose] def addrDisjointC {r : Nat} (sep : List (Fin r × Fin r)) (a b : SymExpr r) : Bool :=
  match splitSignedOff a, splitSignedOff b with
  | (none, false, k₁), (none, false, k₂) => k₁ != k₂
  | (some x₁, neg₁, k₁), (some x₂, neg₂, k₂) =>
    if x₁.beq x₂ then
      match neg₁, neg₂ with
      | false, false => k₁ != k₂
      | true, false => 0 < k₂
      | false, true => 0 < k₁
      | true, true => false
    else isSepPair sep x₁ x₂ neg₁ k₁ neg₂ || isSepPair sep x₂ x₁ neg₂ k₂ neg₁
  | _, _ => false

private theorem splitSignedOff_eval {r : Nat} (d : RAMData r) (e : SymExpr r) :
    match splitSignedOff e with
    | (none, _, k) => e.eval d = k
    | (some x, false, k) => e.eval d = x.eval d + k
    | (some x, true, k) => e.eval d = x.eval d - k := by
  cases e with
  | const k => rfl
  | initReg i => simp [splitSignedOff, SymExpr.eval]
  | load m a => simp [splitSignedOff, SymExpr.eval]
  | bin op l r' =>
    cases op <;> cases r' <;> simp [splitSignedOff, SymExpr.eval, RAMBinOp.eval]

theorem addrDisjointC_sound {r : Nat} {sep : List (Fin r × Fin r)} {a b : SymExpr r}
    {d : RAMData r} (hSep : SepBases sep d) (h : addrDisjointC sep a b = true) :
    a.eval d ≠ b.eval d := by
  have ha := splitSignedOff_eval d a; have hb := splitSignedOff_eval d b
  unfold addrDisjointC at h
  rcases h1 : splitSignedOff a with ⟨o₁, n₁, k₁⟩; rcases h2 : splitSignedOff b with ⟨o₂, n₂, k₂⟩
  rw [h1] at ha h; rw [h2] at hb h
  cases o₁ with
  | none =>
    cases n₁ <;> cases o₂ <;> cases n₂ <;> simp at h
    rw [ha, hb]; exact h
  | some x₁ =>
    cases o₂ with
    | none => simp at h
    | some x₂ =>
      dsimp only at h
      split at h
      · rename_i hEq; have hx := SymExpr.eq_of_beq hEq; subst hx
        cases n₁ <;> cases n₂ <;> simp at h <;> rw [ha, hb] <;> omega
      · rw [Bool.or_eq_true] at h
        rcases h with hlt | hgt
        · have := isSepPair_sound (kHi := k₂) hSep hlt
          cases n₁ <;> cases n₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> rw [ha, hb] <;> omega
        · have := isSepPair_sound (kHi := k₁) hSep hgt
          cases n₁ <;> cases n₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> rw [ha, hb] <;> omega

@[expose] def symMemReadC {r : Nat} (sep : List (Fin r × Fin r)) : SymMem r → SymExpr r → SymExpr r
  | .init, a => .load .init a
  | .store base a' v, a =>
    if a.beq a' then v
    else if addrDisjointC sep a a' then symMemReadC sep base a
    else .load (.store base a' v) a

theorem symMemReadC_eval {r : Nat} {sep : List (Fin r × Fin r)} (d : RAMData r)
    (hSep : SepBases sep d) :
    ∀ (m : SymMem r) (a : SymExpr r), (symMemReadC sep m a).eval d = m.eval d (a.eval d)
  | .init, _ => rfl
  | .store base a' v, a => by
    unfold symMemReadC; split
    · rename_i hEq; rw [SymExpr.eq_of_beq hEq]; simp [SymMem.eval]
    · split
      · rename_i _ hD
        simp [SymMem.eval, Function.update_of_ne (addrDisjointC_sound hSep hD), symMemReadC_eval d hSep base a]
      · rfl

@[expose] def symExecInstrC {r : Nat} (sep : List (Fin r × Fin r)) (i : RAMInstr r) :
    SymState r → Option (SymState r)
  | ⟨regs, mem, sObl, tObl, steps⟩ =>
    match i with
    | .const d v => some ⟨SymRegs.set regs d (.const v), mem, .const v :: sObl, tObl, steps + 1⟩
    | .copy d s => some ⟨SymRegs.set regs d (SymRegs.get regs s), mem, sObl, tObl, steps + 1⟩
    | .bin f d a b =>
      let res := simpBinC f (SymRegs.get regs a) (SymRegs.get regs b)
      some ⟨SymRegs.set regs d res, mem, res :: sObl, tObl, steps + 1⟩
    | .load d a =>
      let addr := SymRegs.get regs a
      some ⟨SymRegs.set regs d (symMemReadC sep mem addr), mem, sObl, addr :: tObl, steps + 1⟩
    | .store a s =>
      let addr := SymRegs.get regs a
      let val := SymRegs.get regs s
      some ⟨regs, .store mem addr val, sObl, addr :: tObl, steps + 1⟩
    | _ => none

@[expose] def symExecCSep {r : Nat} (sep : List (Fin r × Fin r)) :
    List (RAMInstr r) → SymState r → Option (SymState r)
  | [], st => some st
  | i :: is, st => match symExecInstrC sep i st with | none => none | some st' => symExecCSep sep is st'

abbrev symExecC {r : Nat} : List (RAMInstr r) → SymState r → Option (SymState r) :=
  symExecCSep []

private theorem symExecInstrC_sound {r : Nat} {sep : List (Fin r × Fin r)} {i : RAMInstr r}
    {st st' : SymState r} (h : symExecInstrC sep i st = some st') :
    st'.steps = st.steps + 1 ∧
    (∀ e ∈ st.safeObls, e ∈ st'.safeObls) ∧
    (∀ e ∈ st.touchObls, e ∈ st'.touchObls) ∧
    (∀ (d0 : RAMData r) (c : RAMCfg r), SepBases sep d0 → st.MatchesData d0 c.data →
      st'.MatchesData d0 (exec i c).data ∧
      (∀ w, (∀ e ∈ st'.safeObls, Fits w (e.eval d0)) → Safe w i c) ∧
      (∀ B, (∀ e ∈ st'.touchObls, e.eval d0 < B) → InstrTouchedBelow B i c)) := by
  rcases st with ⟨regs, mem, sObl, tObl, steps⟩
  cases i with
  | const d v =>
    simp only [symExecInstrC, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ hx => List.mem_cons_of_mem _ hx, fun _ hx => hx, fun d0 c _ ⟨hr, hm⟩ => ⟨⟨?_, hm⟩, ?_, fun _ _ => trivial⟩⟩
    · simp only [exec, MainSecurity.RAMData.set, SymRegs.eval_set, hr, SymExpr.eval]
    · intro w hS; exact hS (.const v) (List.mem_cons_self ..)
  | copy d s =>
    simp only [symExecInstrC, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ hx => hx, fun _ hx => hx, fun d0 c _ ⟨hr, hm⟩ => ⟨⟨?_, hm⟩, fun _ _ => trivial, fun _ _ => trivial⟩⟩
    simp only [exec, MainSecurity.RAMData.set, SymRegs.eval_set, hr, SymRegs.eval]
  | bin f d a b =>
    simp only [symExecInstrC, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ hx => List.mem_cons_of_mem _ hx, fun _ hx => hx, fun d0 c _ ⟨hr, hm⟩ => ⟨⟨?_, hm⟩, ?_, fun _ _ => trivial⟩⟩
    · simp only [exec, MainSecurity.RAMData.set, SymRegs.eval_set, hr, simpBinC_eval, SymRegs.eval]
    · intro w hS; have hf := hS _ (List.mem_cons_self ..)
      simpa only [Safe, hr, simpBinC_eval, SymRegs.eval] using hf
  | load d a =>
    simp only [symExecInstrC, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx, fun d0 c hSep ⟨hr, hm⟩ => ⟨⟨?_, hm⟩, fun _ _ => trivial, ?_⟩⟩
    · simp only [exec, MainSecurity.RAMData.set, SymRegs.eval_set, hr, hm, symMemReadC_eval d0 hSep, SymRegs.eval]
    · intro B hB; have hlt := hB _ (List.mem_cons_self ..); simpa only [InstrTouchedBelow, hr, SymRegs.eval] using hlt
  | store a s =>
    simp only [symExecInstrC, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun _ hx => hx, fun _ hx => List.mem_cons_of_mem _ hx, fun d0 c _ ⟨hr, hm⟩ => ⟨⟨hr, ?_⟩, fun _ _ => trivial, ?_⟩⟩
    · simp only [exec, SymMem.eval, hr, hm, SymRegs.eval]
    · intro B hB; have hlt := hB _ (List.mem_cons_self ..); simpa only [InstrTouchedBelow, hr, SymRegs.eval] using hlt
  | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => simp [symExecInstrC] at h

theorem symExecCSep_sound {r : Nat} (sep : List (Fin r × Fin r)) :
    ∀ (is : List (RAMInstr r)) (st0 st1 : SymState r),
    symExecCSep sep is st0 = some st1 →
    st1.steps = st0.steps + is.length ∧
    (∀ e ∈ st0.safeObls, e ∈ st1.safeObls) ∧ (∀ e ∈ st0.touchObls, e ∈ st1.touchObls) ∧
    (∀ (d0 : RAMData r) (c : RAMCfg r), SepBases sep d0 → st0.MatchesData d0 c.data →
      st1.MatchesData d0 (execs is c).data ∧
      (∀ w, (∀ e ∈ st1.safeObls, Fits w (e.eval d0)) → SafeAll w is c) ∧
      (∀ B, (∀ e ∈ st1.touchObls, e.eval d0 < B) → InstrsTouchedBelow B is c))
  | [], st0, st1, h => by
    simp only [symExecCSep, Option.some.injEq] at h; subst h
    exact ⟨by simp, fun _ hx => hx, fun _ hx => hx, fun _ _ _ hm => ⟨hm, fun _ _ => trivial, fun _ _ => trivial⟩⟩
  | i :: is, st0, st1, h => by
    simp only [symExecCSep] at h
    cases hi : symExecInstrC sep i st0 with
    | none => simp [hi] at h
    | some stM =>
      rw [hi] at h
      obtain ⟨hstI, hsI, htI, hsemI⟩ := symExecInstrC_sound hi
      obtain ⟨hstR, hsR, htR, hsemR⟩ := symExecCSep_sound sep is stM st1 h
      refine ⟨by simp [hstI, hstR]; omega, fun e he => hsR e (hsI e he), fun e he => htR e (htI e he), fun d0 c hSep hm => ?_⟩
      obtain ⟨hm1, hsafe1, htch1⟩ := hsemI d0 c hSep hm
      obtain ⟨hm2, hsafe2, htch2⟩ := hsemR d0 (exec i c) hSep hm1
      exact ⟨hm2, fun w hS => ⟨hsafe1 w fun e he => hS e (hsR e he), hsafe2 w hS⟩,
        fun B hB => ⟨htch1 B fun e he => hB e (htR e he), htch2 B hB⟩⟩

theorem symExecCSep_init_sound {r : Nat} {sep : List (Fin r × Fin r)} {is : List (RAMInstr r)}
    {st : SymState r} (h : symExecCSep sep is (SymState.init r) = some st) :
    is.length = st.steps ∧
    (∀ (c : RAMCfg r), SepBases sep c.data →
      (execs is c).data.regs = SymRegs.eval st.regs c.data ∧
      (execs is c).data.mem = st.mem.eval c.data ∧
      (∀ w, SafeAllObls w c.data st.safeObls → SafeAll w is c) ∧
      (∀ B, TouchAllObls B c.data st.touchObls → InstrsTouchedBelow B is c)) := by
  obtain ⟨hsteps, _, _, hsem⟩ := symExecCSep_sound sep is (SymState.init r) st h
  refine ⟨by simpa [SymState.init] using hsteps.symm, fun c hSep => ?_⟩
  obtain ⟨⟨hregs, hmem⟩, hsafe, htch⟩ := hsem c.data c hSep (SymState.matchesData_init c.data)
  exact ⟨hregs, hmem, fun w hS => hsafe w ((safeAllObls_iff w c.data st.safeObls).mp hS),
    fun B hB => htch B ((touchAllObls_iff B c.data st.touchObls).mp hB)⟩

theorem symExecC_init_sound {r : Nat} {is : List (RAMInstr r)} {st : SymState r}
    (h : symExecC is (SymState.init r) = some st) :
    is.length = st.steps ∧
    (∀ (c : RAMCfg r), (execs is c).data.regs = SymRegs.eval st.regs c.data ∧
      (execs is c).data.mem = st.mem.eval c.data ∧
      (∀ w, SafeAllObls w c.data st.safeObls → SafeAll w is c) ∧
      (∀ B, TouchAllObls B c.data st.touchObls → InstrsTouchedBelow B is c)) :=
  let ⟨hs, hf⟩ := symExecCSep_init_sound h
  ⟨hs, fun c => hf c (sepBases_nil c.data)⟩

/-! ### Strict step-by-step `csym_run` tactic & opaque-state `DetTAt` / `DetT` combinators -/

private meta partial def normSymShallow (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  match e.getAppFnArgs with
  | (``SymExpr.const, #[r, k]) =>
    if k.isRawNatLit || k.hasFVar then return e
    return Lean.mkApp2 e.getAppFn r (← Lean.Meta.whnf k)
  | (``SymExpr.initReg, _) | (``SymExpr.bin, _) | (``SymExpr.load, _) => return e
  | _ =>
    let eW ← Lean.Meta.whnf e
    match eW.getAppFnArgs with
    | (``SymExpr.const, #[r, k]) =>
      if k.isRawNatLit || k.hasFVar then return eW
      return Lean.mkApp2 eW.getAppFn r (← Lean.Meta.whnf k)
    | (``SymExpr.bin, #[r, op, a, b]) =>
      return Lean.mkApp4 eW.getAppFn r op (← normSymShallow a) (← normSymShallow b)
    | (``SymExpr.load, #[r, m, a]) =>
      let mW ← match m.getAppFnArgs with
        | (``SymMem.init, _) | (``SymMem.store, _) => pure m
        | _ => Lean.Meta.whnf m
      return Lean.mkApp3 eW.getAppFn r mW (← normSymShallow a)
    | _ => return eW

private meta def normMemStep (prevMem e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if e == prevMem then return e
  let eW ← match e.getAppFnArgs with
    | (``SymMem.init, _) | (``SymMem.store, _) => pure e
    | _ => Lean.Meta.whnf e
  match eW.getAppFnArgs with
  | (``SymMem.store, #[r, m, a, v]) =>
    return Lean.mkApp4 eW.getAppFn r m (← normSymShallow a) (← normSymShallow v)
  | _ => return eW

private meta partial def normRegsStep (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let eW ← Lean.Meta.whnf e
  match eW.getAppFnArgs with
  | (``List.cons, #[α, hd, tl]) =>
    let hdW ← Lean.Meta.whnf hd
    let hd' ← match hdW.getAppFnArgs with
      | (``Prod.mk, #[a, b, r, v]) => pure <| Lean.mkApp4 hdW.getAppFn a b r (← normSymShallow v)
      | _ => pure hdW
    return Lean.mkApp3 eW.getAppFn α hd' (← normRegsStep tl)
  | _ => return eW

private meta def normOblStep (prevObl e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if e == prevObl then return e
  let eW ← match e.getAppFnArgs with
    | (``List.nil, _) | (``List.cons, _) => pure e
    | _ => Lean.Meta.whnf e
  match eW.getAppFnArgs with
  | (``List.cons, #[α, hd, tl]) => return Lean.mkApp3 eW.getAppFn α (← normSymShallow hd) tl
  | _ => return eW

private meta partial def csymRunSteps (rExpr sepExpr codeExpr stExpr : Lean.Expr) :
    Lean.MetaM Lean.Expr := do
  let codeW ← Lean.Meta.whnf codeExpr
  match codeW.getAppFnArgs with
  | (``List.nil, _) => return stExpr
  | (``List.cons, #[_, iExpr, isExpr]) =>
    let (_, prevRegs, prevMem, prevSObl, prevTObl) :=
      match stExpr.getAppFnArgs with
      | (``SymState.mk, #[_, rg, mm, so, tob, _]) => (true, rg, mm, so, tob)
      | _ => (false, stExpr, stExpr, stExpr, stExpr)
    let stepLhs ← Lean.Meta.mkAppOptM ``symExecInstrC
      #[some rExpr, some sepExpr, some iExpr, some stExpr]
    let stepW ← Lean.Meta.whnf stepLhs
    let (``Option.some, #[_, st1Raw]) := stepW.getAppFnArgs
      | throwError "csym_run: symExecInstrC returned {stepW}"
    let st1W ← Lean.Meta.whnf st1Raw
    let (``SymState.mk, #[r, regs, mem, sObl, tObl, steps]) := st1W.getAppFnArgs
      | throwError "csym_run: expected SymState.mk"
    let regs' ← if regs == prevRegs then pure regs else normRegsStep regs
    let mem' ← normMemStep prevMem mem
    let sObl' ← normOblStep prevSObl sObl
    let tObl' ← normOblStep prevTObl tObl
    let steps' ← Lean.Meta.whnf steps
    let st1 := Lean.mkApp6 st1W.getAppFn r regs' mem' sObl' tObl' steps'
    csymRunSteps rExpr sepExpr isExpr st1
  | _ => throwError "csym_run: code did not reduce to nil/cons: {codeW}"

elab "csym_run" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "csym_run: expected equality"
  let (rExpr, sepExpr, codeExpr, stExpr) ←
    if lhs.isAppOfArity ``symExecCSep 4 then
      let a := lhs.getAppArgs; pure (a[0]!, a[1]!, a[2]!, a[3]!)
    else if lhs.isAppOfArity ``symExecC 3 then
      let a := lhs.getAppArgs
      let finR ← Lean.Meta.mkAppM ``Fin #[a[0]!]
      let prodTy ← Lean.Meta.mkAppM ``Prod #[finR, finR]
      let nilSep ← Lean.Meta.mkAppOptM ``List.nil #[some prodTy]
      pure (a[0]!, nilSep, a[1]!, a[2]!)
    else throwError "csym_run: expected symExecCSep or symExecC, got {lhs}"
  let stInit ← Lean.Meta.whnf stExpr
  let stFinal ← csymRunSteps rExpr sepExpr codeExpr stInit
  let someFinal ← Lean.Meta.mkAppM ``Option.some #[stFinal]
  if !(← Lean.Meta.isDefEq someFinal rhs) then
    throwError "csym_run: reduced LHS does not unify with RHS"
  g.assign (← Lean.Meta.mkEqRefl someFinal)

elab "csym_get_red" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "csym_get_red: expected eq"
  let (``SymExpr.eval, #[r, d, e]) := lhs.getAppFnArgs | throwError "csym_get_red: expected SymExpr.eval"
  let ng ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq (Lean.mkApp3 lhs.getAppFn r d (← Lean.Meta.whnf e)) rhs)
  g.assign ng; Lean.Elab.Tactic.replaceMainGoal [ng.mvarId!]

theorem fits_le {w a b : Nat} (hb : Fits w b) (h : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt h hb

macro "csym_run_d" d:ident : tactic => `(tactic| (dsimp only [$d:ident]; csym_run))
macro "csym_eval" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [SafeAllObls, TouchAllObls, SymMem.eval, SymExpr.eval, RAMBinOp.eval,
    BitVec.toNat_ofNat, goto, ite_true, ite_false, true_and, and_true, $ls,*] $(loc)?)
macro "csym_reg" hr:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try dsimp only [goto])
    rw [$hr:term]
    dsimp only [SymRegs.eval]
    (try csym_get_red)
    simp only [SymMem.eval, SymExpr.eval, RAMBinOp.eval, BitVec.toNat_ofNat, goto,
      ite_true, ite_false, true_and, and_true, $ls,*]))
elab "csym_fits" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isConstOf ``True then
    g.assign (Lean.mkConst ``True.intro); return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible assumption)))) then return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible rfl)))) then return
  if ty.isAppOfArity ``Fits 2 then
    let wExpr := ty.appFn!.appArg!
    let target := ty.appArg!
    let lctx ← Lean.getLCtx
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← Lean.instantiateMVars ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| decide))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← Lean.instantiateMVars ld.type
      if lty.isAppOfArity ``Fits 2 then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``fits_le #[some wExpr, some target, some lty.appArg!, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← Lean.instantiateMVars ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
  Lean.Elab.Tactic.evalTactic (← `(tactic| omega))

macro "csym_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try csym_fits))
macro "csym_touch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try (first | exact True.intro | with_reducible rfl | with_reducible assumption | omega)))

section DetBridge
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem csym_reg_keep {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data) (i : Fin numRegs)
    (h : SymRegs.hasReg regs i = false := by rfl) : c1.data.regs i = c.data.regs i := by
  rw [hr, SymRegs.eval_of_not_hasReg _ _ _ h]

theorem detTAt_csym (la : Nat) {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hCont : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data →
      DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - la) B)
    (hla : steps = la := by rfl) (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  obtain ⟨hsteps, hsem⟩ := symExecC_init_sound hrun
  obtain ⟨hregs, hmem, hs, htc⟩ := hsem c
  exact detTAt_straight hb (hs w hsafe) (htc B htch)
    (hCont (execs code c) (execs_queries code c) hregs hmem) (hsteps.trans hla) ho hL hT

theorem detTAt_csym_end {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hPost : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data → Post c1)
    (hL : steps = L := by rfl) (ho : o1 = o := by omega) (hT : L ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  obtain ⟨hsteps, hsem⟩ := symExecC_init_sound hrun
  obtain ⟨hregs, hmem, hs, htc⟩ := hsem c
  exact detTAt_straight_end hb (hs w hsafe) (htc B htch)
    (hPost (execs code c) (execs_queries code c) hregs hmem) (hsteps.trans hL) ho hT

theorem detTAt_csym_ns (la : Nat) {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hCont : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = c.data.mem →
      DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - la) B)
    (hla : steps = la := by rfl) (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_csym la hb hrun hsafe htch hCont hla ho hL hT

theorem detTAt_csym_ns_end {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hPost : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = c.data.mem → Post c1)
    (hL : steps = L := by rfl) (ho : o1 = o := by omega) (hT : L ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_csym_end hb hrun hsafe htch hPost hL ho hT

theorem detT_csym_mk {o L : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data sObl)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data tObl)
    (hPost : ∀ c, Pre c → ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data → Q c c1)
    (hL : steps = L := by rfl) :
    DetT (spec := spec) w M p o L Pre (execs code) Q L B := by
  obtain ⟨hsteps, hsem⟩ := symExecC_init_sound hrun
  exact detT_straight_mk hb (hsteps.trans hL) (fun c hc => (hsem c).2.2.1 w (hsafe c hc))
    (fun c hc => (hsem c).2.2.2 (B c) (htch c hc))
    (fun c hc => hPost c hc (execs code c) (execs_queries code c) (hsem c).1 (hsem c).2.1)

theorem detT_csym_ns_mk {o L : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o code)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data sObl)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data tObl)
    (hPost : ∀ c, Pre c → ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = c.data.mem → Q c c1)
    (hL : steps = L := by rfl) :
    DetT (spec := spec) w M p o L Pre (execs code) Q L B :=
  detT_csym_mk hb hrun hsafe htch hPost hL

theorem detTAt_csym_sep (sep : List (Fin numRegs × Fin numRegs)) (la : Nat)
    {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecCSep sep code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsep : SepBases sep c.data) (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hCont : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data →
      DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - la) B)
    (hla : steps = la := by rfl) (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  obtain ⟨hsteps, hsem⟩ := symExecCSep_init_sound hrun
  obtain ⟨hregs, hmem, hs, htc⟩ := hsem c hsep
  exact detTAt_straight hb (hs w hsafe) (htc B htch)
    (hCont (execs code c) (execs_queries code c) hregs hmem) (hsteps.trans hla) ho hL hT

theorem detTAt_csym_sep_end (sep : List (Fin numRegs × Fin numRegs))
    {o o1 L T B : Nat} {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 code)
    (hrun : symExecCSep sep code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsep : SepBases sep c.data) (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls B c.data tObl)
    (hPost : ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data → Post c1)
    (hL : steps = L := by rfl) (ho : o1 = o := by omega) (hT : L ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  obtain ⟨hsteps, hsem⟩ := symExecCSep_init_sound hrun
  obtain ⟨hregs, hmem, hs, htc⟩ := hsem c hsep
  exact detTAt_straight_end hb (hs w hsafe) (htc B htch)
    (hPost (execs code c) (execs_queries code c) hregs hmem) (hsteps.trans hL) ho hT

theorem detT_csym_sep_mk (sep : List (Fin numRegs × Fin numRegs)) {o L : Nat}
    {code : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {mem : SymMem numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o code)
    (hrun : symExecCSep sep code (SymState.init numRegs) = some ⟨regs, mem, sObl, tObl, steps⟩)
    (hsep : ∀ c, Pre c → SepBases sep c.data)
    (hsafe : ∀ c, Pre c → SafeAllObls w c.data sObl)
    (htch : ∀ c, Pre c → TouchAllObls (B c) c.data tObl)
    (hPost : ∀ c, Pre c → ∀ c1 : RAMCfg numRegs, c1.queries = c.queries →
      c1.data.regs = SymRegs.eval regs c.data → c1.data.mem = mem.eval c.data → Q c c1)
    (hL : steps = L := by rfl) :
    DetT (spec := spec) w M p o L Pre (execs code) Q L B := by
  obtain ⟨hsteps, hsem⟩ := symExecCSep_init_sound hrun
  exact detT_straight_mk hb (hsteps.trans hL) (fun c hc => (hsem c (hsep c hc)).2.2.1 w (hsafe c hc))
    (fun c hc => (hsem c (hsep c hc)).2.2.2 (B c) (htch c hc))
    (fun c hc => hPost c hc (execs code c) (execs_queries code c) (hsem c (hsep c hc)).1 (hsem c (hsep c hc)).2.1)

theorem upd_add_ne {m : Nat → Nat} {base a b v : Nat} (h : a ≠ b := by decide) :
    Function.update m (base + a) v (base + b) = m (base + b) :=
  Function.update_of_ne (fun he => h (Nat.add_left_cancel he).symm) _ _

theorem upd_add_ne0 {m : Nat → Nat} {base a v : Nat} (h : a ≠ 0 := by decide) :
    Function.update m (base + a) v base = m base :=
  Function.update_of_ne (fun he => h (by omega)) _ _

theorem blkSplitAt {o oB : Nat} {A B : List (RAMInstr numRegs)} (hb : BlockAt p o (A ++ B))
    (h : o + A.length = oB := by omega) : BlockAt p o A ∧ BlockAt p oB B :=
  ⟨hb.left, h ▸ hb.right⟩

theorem sTB {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetTB (spec := spec) w M p o1 la Pre Q tA (fun _ => B)) (hc : Pre c)
    (hCont : ∀ c1, Q c c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : la ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detTB hA hc le_rfl hCont ho hL hT

theorem sTBe {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetTB (spec := spec) w M p o1 la Pre Q tA (fun _ => B)) (hc : Pre c) (hPost : ∀ c1, Q c c1 → Post c1)
    (ho : o1 = o := by omega) (hL : la = L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detTB_end hA hc le_rfl hPost ho hL hT

theorem sT {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetT (spec := spec) w M p o1 la Pre g Q tA (fun _ => B)) (hc : Pre c)
    (hCont : ∀ c1, Q c c1 → DetTAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA) B)
    (ho : o1 = o := by omega) (hL : la ≤ L := by omega) (hT : tA ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detT hA hc le_rfl hCont ho hL hT

theorem sTe {o o1 la tA L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hA : DetT (spec := spec) w M p o1 la Pre g Q tA (fun _ => B)) (hc : Pre c)
    (hPost : ∀ c1, Q c c1 → Post c1) (ho : o1 = o := by omega) (hL : la = L := by omega)
    (hT : tA ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step_detT_end hA hc le_rfl hPost ho hL hT

theorem iteStep (P : Prop) [Decidable P] (Mid : RAMCfg numRegs → Prop) (le lt tI : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T B : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1))
    (hc : condHolds c cnd = true ↔ P)
    (hT : P → BlockAt p (o1 + le + 2) t →
      DetTAt (spec := spec) w M p (o1 + le + 2) lt (goto c (o1 + le + 2)) Mid (tI - 1) B)
    (hE : ¬ P → BlockAt p (o1 + 1) e →
      DetTAt (spec := spec) w M p (o1 + 1) le (goto c (o1 + 1)) (fun c1 => Mid (goto c1 (o1 + (le + 2 + lt)))) (tI - 2) B)
    (hCont : ∀ c1, Mid c1 → DetTAt (spec := spec) w M p (o1 + (le + 2 + lt)) (L - (le + 2 + lt)) c1 Post (T - tI) B)
    (hle : e.length = le := by simp only [List.length_append, List.length_cons, List.length_nil, iteCode_length])
    (hlt : t.length = lt := by simp only [List.length_append, List.length_cons, List.length_nil, iteCode_length])
    (ho : o1 = o := by omega) (hL : le + 2 + lt ≤ L := by omega) (hT2 : 2 ≤ tI := by omega)
    (htI : tI ≤ T := by omega) : DetTAt (spec := spec) w M p o L c Post T B :=
  detTAt_step (detTAt_ite_cases P hb hc (fun hP h => hle ▸ hlt ▸ hT hP (hle ▸ h))
    (fun hP h => hle ▸ hlt ▸ hE hP h) rfl (by rw [hle, hlt]) hT2) ho hCont hL htI

end DetBridge

macro "csym_dec" : tactic => `(tactic| decide)
macro "csym_om" : tactic => `(tactic| omega)
macro "upd_fast" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try simp (discharger := csym_dec) only [Function.update_self, upd_add_ne, upd_add_ne0] $(loc)?
    try simp (discharger := csym_om) only [Function.update_self, Function.update_of_ne] $(loc)?))

macro "csym_step" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_step" la:term:max hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_step_ns" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_step_ns" la:term:max hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_end" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_end" hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_end_ns" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))
macro "csym_end_ns" hb:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by csym_run)
      (by csym_safe [$ls,*]) (by csym_touch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))

end CleanSymExec

end Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
