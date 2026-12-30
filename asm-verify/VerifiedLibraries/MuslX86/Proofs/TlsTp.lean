/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
public import VerifiedLibraries.MuslX86.Proofs.CrtInit
public import VerifiedLibraries.MuslX86.Proofs.MemOps
public import ProofLib.X86.Lowering.Placement
import VerifiedLibraries.MuslX86.Proofs.Exit
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Static TLS Placement, Shared Step Helpers, & `__init_tp` (`VerifiedLibraries.MuslX86.Proofs.TlsTp`)

Defines `MuslX86TlsPlacement`, `staticTp`, `initTlsCodeBundle`, `initLibcCodeBundle`,
`MuslX86CrtGlobalsInit`, `initLibcFnSpec`, shared relocated-instruction step helpers,
and proves `init_tp_fnSpecAt` (`__init_tp`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement, Bundles, & Public Contracts -/

/-- Symbol-resolution and weak-binding obligations for `__init_libc`, `__init_tls`, `__copy_tls`,
    `__init_tp`, `__set_thread_area`, `__init_ssp`, `memset`, and static musl globals. -/
public structure MuslX86TlsPlacement (pl : LinkPlacement) : Prop where
  init_libc_addr : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtomId := by decide
  memset_addr : pl.symAddr "memset" = pl.atomAddr memsetAtomId := by decide
  memset_def : pl.isUndefWeakTarget (.sym "memset" false) = false := by decide
  init_tls_addr : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtomId := by decide
  init_tls_def : pl.isUndefWeakTarget (.sym "__init_tls" false) = false := by decide
  copy_tls_addr : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtomId := by decide
  copy_tls_def : pl.isUndefWeakTarget (.sym "__copy_tls" false) = false := by decide
  init_tp_addr : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtomId := by decide
  init_tp_def : pl.isUndefWeakTarget (.sym "__init_tp" false) = false := by decide
  set_thread_area_addr : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtomId := by decide
  set_thread_area_def : pl.isUndefWeakTarget (.sym "__set_thread_area" false) = false := by decide
  init_ssp_addr : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtomId := by decide
  init_ssp_def : pl.isUndefWeakTarget (.sym "__init_ssp" true) = false := by decide
  dynamic_undef : pl.isUndefWeakTarget (.sym "_DYNAMIC" true) = true := by decide
  default_stacksize_addr : pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtomId := by decide
  default_stacksize_def : pl.isUndefWeakTarget (.sym "__default_stacksize" false) = false := by decide
  builtin_tls_align8 : (pl.atomAddr builtin_tlsAtomId).toNat % 8 = 0 := by decide
  libc_addr : pl.symAddr "__libc" = pl.atomAddr libcAtomId := by decide
  libc_def : pl.isUndefWeakTarget (.sym "__libc" false) = false := by decide
  sysinfo_addr : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtomId := by decide
  sysinfo_def : pl.isUndefWeakTarget (.sym "__sysinfo" false) = false := by decide
  hwcap_addr : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtomId := by decide
  hwcap_def : pl.isUndefWeakTarget (.sym "__hwcap" false) = false := by decide
  environ_addr : pl.symAddr "__environ" = pl.atomAddr environAtomId := by decide
  environ_def : pl.isUndefWeakTarget (.sym "__environ" false) = false := by decide
  progname_addr : pl.symAddr "__progname" = pl.atomAddr prognameAtomId := by decide
  progname_def : pl.isUndefWeakTarget (.sym "__progname" false) = false := by decide
  progname_full_addr : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtomId := by decide
  progname_full_def : pl.isUndefWeakTarget (.sym "__progname_full" false) = false := by decide

/-- Canonical static thread pointer installed by `__init_tls` inside `builtin_tls`. -/
@[expose] public def staticTp (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr builtin_tlsAtomId + 0x18#64

/-- Persistent code bundle for `__init_tls` (`__init_tls`, `__copy_tls`, `__init_tp`, `__set_thread_area`). -/
@[expose] public def initTlsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗
  CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗
  CodeAtomLoaded set_thread_areaAtom pl

/-- Persistent code bundle for `__init_libc` (`__init_libc`, `memset`, `initTlsCodeBundle`, `__init_ssp`). -/
@[expose] public def initLibcCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  initTlsCodeBundle pl ∗
  CodeAtomLoaded init_sspAtom pl

public instance sepPersistent_initTlsCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initTlsCodeBundle pl) := by unfold initTlsCodeBundle; infer_instance

public instance sepPersistent_initLibcCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initLibcCodeBundle pl) := by unfold initLibcCodeBundle; infer_instance

/-- Initial writable `.data` and zero-filled `.bss` musl globals consumed by `__init_libc`. -/
@[expose] public def MuslX86CrtGlobalsInit (pl : LinkPlacement) : X86.SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗
  BssDataAtomInit main_tlsAtom pl ∗
  BssDataAtomInit builtin_tlsAtom pl ∗
  BssDataAtomInit libcAtom pl ∗
  BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗
  BssDataAtomInit environAtom pl ∗
  BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit progname_fullAtom pl

/-- Deterministic `argv[0]` pointer placed at `[sp + 8]` (`0#64` when `argv` is empty). -/
@[expose] public def execveArgv0 (inputs : ProcessInputs) : BitVec 64 :=
  if h : 0 < inputs.argv.length then
    (execveArgvAddrs inputs)[0]'(by
      rw [execveArgvAddrs, ElfInitCore.length_execveArgvAddrsFor]; exact h)
  else 0#64

/-- Contract for `__init_libc(envp, argv0)` on a static binary without `PT_TLS`: consumes
    `MuslX86CrtGlobalsInit pl` and `fsBaseOwn oldFs`, and delivers `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl)`. -/
@[expose] public def initLibcFnSpec (pl : LinkPlacement) (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 480
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 envp :: .int .w64 pn :: _ =>
          ⌜envp = execveEnvpPtr sp inputs ∧ pn = execveArgv0 inputs ∧
           phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
           phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
           (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          MuslX86CrtGlobalsInit pl ∗
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) }

/-! ## 2. Compact Relocated-Instruction & Separation Helpers -/

public theorem ptsTo_zero_split (addr : BitVec 64) {k n : Nat} (hk : k ≤ n) (hn : n ≤ 2 ^ 64) :
    X86.ptsTo addr .full (List.replicate n 0#8) =
      (X86.ptsTo addr .full (List.replicate k 0#8) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) .full (List.replicate (n - k) 0#8)) := by
  have hrep : List.replicate n (0#8 : BitVec 8) = List.replicate k 0#8 ++ List.replicate (n - k) 0#8 := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hlt : i < k
    · simp
    · simp
  rw [hrep, X86.ptsTo_append (by simp; omega), List.length_replicate]

private theorem leBytes64_zero : X86.Obj.leBytes64 0#64 = List.replicate 8 0#8 := rfl
private theorem leBytes32_zero : X86.Obj.leBytes32 0#32 = List.replicate 4 0#8 := rfl

public theorem pc32_target_eq {pc tgt : BitVec 64} {addend : Int} {off len : Nat}
    (hin : X86.Obj.relocInRange .pc32 pc tgt addend = true)
    (hnext : BitVec.ofNat 64 len + BitVec.ofInt 64 addend = BitVec.ofNat 64 off) :
    pc + BitVec.ofNat 64 len + (X86.Obj.word32OfBytesLE (patchCodeRelocBytes .pc32 pc tgt addend) 0).signExtend 64 =
      tgt + BitVec.ofNat 64 off := by
  have hw : X86.Obj.word32OfBytesLE (patchCodeRelocBytes .pc32 pc tgt addend) 0 =
      X86.Obj.relocWord32 .pc32 pc tgt addend := by
    unfold patchCodeRelocBytes X86.Obj.relocPatchBytes; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
  rw [hw, signExtend64_relocWord32_pcRel (Or.inl rfl) hin]
  calc pc + BitVec.ofNat 64 len + (tgt + BitVec.ofInt 64 addend - pc)
      = (tgt + BitVec.ofInt 64 addend - pc) + pc + BitVec.ofNat 64 len := by ac_rfl
    _ = tgt + BitVec.ofInt 64 addend + BitVec.ofNat 64 len := by rw [BitVec.sub_add_cancel]
    _ = tgt + (BitVec.ofNat 64 len + BitVec.ofInt 64 addend) := by ac_rfl
    _ = tgt + BitVec.ofNat 64 off := by rw [hnext]

private theorem plt32_target_eq {pc tgt : BitVec 64}
    (hin : X86.Obj.relocInRange .plt32 pc tgt (-4) = true) :
    pc + 4#64 + (X86.Obj.word32OfBytesLE (patchCodeRelocBytes .plt32 pc tgt (-4)) 0).signExtend 64 = tgt := by
  have hw : X86.Obj.word32OfBytesLE (patchCodeRelocBytes .plt32 pc tgt (-4)) 0 =
      X86.Obj.relocWord32 .plt32 pc tgt (-4) := by
    unfold patchCodeRelocBytes X86.Obj.relocPatchBytes; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
  rw [hw, signExtend64_relocWord32_pcRel (Or.inr (Or.inl rfl)) hin]
  have h4 : (4#64 : BitVec 64) + BitVec.ofInt 64 (-4) = 0#64 := by decide
  rw [BitVec.add_comm pc 4#64, BitVec.add_assoc, BitVec.add_comm pc _, BitVec.sub_add_cancel,
    BitVec.add_comm 4#64 _, BitVec.add_assoc, BitVec.add_comm _ 4#64, h4, BitVec.add_zero]

/-- Extract an unrelocated slice from ANY `CodeAtomLoaded atom pl` (even when `atom.relocs ≠ []`). -/
public theorem codeAtomLoaded_noReloc_sub {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)}
    (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    CodeAtomLoaded atom pl ⊢ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

/-- Assemble `codeAt` for a relocated instruction `pre ++ reloc4 ++ suf` directly from `CodeAtomLoaded`. -/
public theorem codeAtomLoaded_reloc_insn {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off : Nat} {pre suf : List (BitVec 8)}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hnoSuf : suf ≠ [] → sliceHasNoReloc atom.relocs (r.offset + 4) suf.length = true)
    (heqSuf : (atom.bytes.drop (r.offset + 4)).take suf.length = suf)
    (hbnd : r.offset + 4 + suf.length ≤ atom.bytes.length)
    (hlen15 : pre.length + 4 + suf.length ≤ 15) :
    let base := pl.atomAddr atom.id
    let pcR := base + BitVec.ofNat 64 r.offset
    let rbs := patchCodeRelocBytes r.kind pcR (pl.codeTargetBase r.target) r.addend
    CodeAtomLoaded atom pl ⊢
      ⌜X86.Obj.relocInRange r.kind pcR (pl.codeTargetBase r.target) r.addend = true⌝ ∗
      X86.codeAt (base + BitVec.ofNat 64 off) (pre ++ rbs ++ suf) := by
  intro base pcR rbs
  have hrbsLen : rbs.length = 4 := by
    unfold rbs; rcases hkind with hk | hk <;> (rw [hk]; rfl)
  have hPre : CodeAtomLoaded atom pl ⊢ X86.codeAt (base + BitVec.ofNat 64 off) pre :=
    codeAtomLoaded_noReloc_sub hnoPre (by omega) heqPre
  have hRel : CodeAtomLoaded atom pl ⊢
      ⌜X86.Obj.relocInRange r.kind pcR (pl.codeTargetBase r.target) r.addend = true⌝ ∗ X86.codeAt pcR rbs := by
    rcases hkind with hk | hk
    · dsimp only [pcR, rbs, base]; rw [hk]; exact codeAtomLoaded_pc32_bytes (pl := pl) hmem hk hnotls
    · dsimp only [pcR, rbs, base]; rw [hk]; exact codeAtomLoaded_plt32_bytes (pl := pl) hmem hk hnotls
  have hSuf : CodeAtomLoaded atom pl ⊢ X86.codeAt (base + BitVec.ofNat 64 (r.offset + 4)) suf := by
    by_cases hs : suf = []
    · subst hs; rw [X86.codeAt_nil]; exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm) (X86.sepConj_elim_right _ _)
    · exact codeAtomLoaded_noReloc_sub (hnoSuf hs) hbnd heqSuf
  have hdup1 : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl :=
    X86.Entails.of_eq (X86.pers_dup _)
  refine X86.Entails.trans hdup1 (X86.Entails.trans (X86.sepConj_mono_left _ hPre) ?_)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans hdup1
    (X86.sepConj_mono hRel hSuf))) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ⌜X86.Obj.relocInRange r.kind pcR (pl.codeTargetBase r.target) r.addend = true⌝ ∗
    (X86.codeAt (base + BitVec.ofNat 64 off) pre ∗
      X86.codeAt pcR rbs ∗ X86.codeAt (base + BitVec.ofNat 64 (r.offset + 4)) suf)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.codeAt_append (by simp [hrbsLen]; omega), X86.codeAt_append (by simp [hrbsLen]; omega),
    bv64_add_ofNat, hoffPre, List.length_append, hrbsLen, bv64_add_ofNat,
    show off + (pre.length + 4) = r.offset + 4 by omega]
  exact X86.Entails.of_eq (by sep_perm)

/-- Extract any 4-byte relocated instruction `pre ++ [b0,b1,b2,b3]` from `CodeAtomLoaded` when the
    patched immediate is either arbitrary (don't-care) or an `abs32` value. -/
public theorem codeAtomLoaded_any4_insn {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {pre : List (BitVec 8)}
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hbnd : off + pre.length + 4 ≤ atom.bytes.length) (hlen15 : pre.length + 4 ≤ 15) :
    CodeAtomLoaded atom pl ⊢
      ∃ₛ (b0 b1 b2 b3 : BitVec 8), X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hPre : X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) pre := by
    rw [← heqPre]; exact codeAt_atom_slice_of_noReloc hreal hnoPre (by omega)
  have hLen4 : ((slice.drop (off + pre.length)).take 4).length = 4 := by simp; omega
  rcases h4 : (slice.drop (off + pre.length)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (simp only [h4, List.length_nil, List.length_cons] at hLen4; omega) | skip
  have hTail : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length)) [b0, b1, b2, b3] := by
    rw [← h4]; exact ProofLib.X86.Lowering.codeAt_subslice (by omega) (by omega)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.Entails.trans (X86.sepConj_mono hPre hTail) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b1)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b2)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b3)
  rw [X86.codeAt_append (by simp; omega), bv64_add_ofNat]
  exact X86.Entails.rfl

/-- Extract an `abs32` instruction `pre ++ [b0,b1,b2,b3]` together with its exact zero-extended target value. -/
public theorem codeAtomLoaded_abs32_insn {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off : Nat} {pre : List (BitVec 8)}
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .abs32) (hadd : r.addend = 0)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hbnd : r.offset + 4 ≤ atom.bytes.length) (hlen15 : pre.length + 4 ≤ 15) :
    CodeAtomLoaded atom pl ⊢
      ∃ₛ (b0 b1 b2 b3 : BitVec 8),
        ⌜(X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64 = pl.codeTargetBase r.target⌝ ∗
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) := by
  unfold CodeAtomLoaded AtomSep.ObjLink.CodeAtomLoadedG
  refine X86.sepExists_elim fun slice => X86.pure_sepConj_elim_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
  have hsimple' : ∀ r' ∈ sortRelocsByOffset atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hsimple r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
  have hr' : r ∈ sortRelocsByOffset atom.relocs := (ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r).mpr hmem
  obtain ⟨_, hrange, htake⟩ := codeAtomRealizesBytes_direct4 hreal.2 hsimple' hr' (by rw [hkind]; rfl)
  rw [hkind, hadd] at hrange htake; simp only [Nat.sub_zero, patchCodeRelocBytes] at htake
  obtain ⟨b0, b1, b2, b3, hbytes, hw32⟩ := word32_take4_eq htake
  have hval : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64 = pl.codeTargetBase r.target := by
    rw [hw32]; simpa using zeroExtend64_relocWord32_abs32 hrange
  have hrealFull : codeAtomRealizesSlice atom pl slice = true := by
    unfold codeAtomRealizesSlice; simp [hreal.1, hreal.2]
  have hPre : X86.codeAt (pl.atomAddr atom.id) slice ⊢ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) pre := by
    rw [← heqPre]; exact codeAt_atom_slice_of_noReloc hrealFull hnoPre (by omega)
  have hTail : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) [b0, b1, b2, b3] := by
    rw [← hbytes]; exact ProofLib.X86.Lowering.codeAt_subslice (by omega) (by omega)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.Entails.trans (X86.sepConj_mono hPre hTail) ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b1)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b2)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ b3)
  refine X86.pure_sepConj_intro_left hval ?_
  rw [X86.codeAt_append (by simp; omega), bv64_add_ofNat, hoffPre]
  exact X86.Entails.rfl

public theorem step_ctx {cfg : RunCfg} {pc nextPc : BitVec 64} {ctx P Q R PreRest : X86.SepProp}
    [X86.SepPersistent ctx] {bs : List (BitVec 8)} {post : BitVec 64 → X86.SepProp}
    (hcode : ctx ⊢ X86.codeAt pc bs)
    (hstep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hperm : PreRest ⊢ P ∗ R)
    (hk : X86.Reaches cfg nextPc (ctx ∗ Q ∗ R) post) : X86.Reaches cfg pc (ctx ∗ PreRest) post :=
  X86.Reaches.mono_pre (X86.sepConj_mono_right ctx hperm) (X86.Reaches.step_code_in_ctx hcode hstep hk)

public theorem step_ctx_exists {α : Sort _} {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx P R PreRest : X86.SepProp} [X86.SepPersistent ctx] {bs : List (BitVec 8)}
    {φ : α → Prop} {Φ : α → X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hcode : ctx ⊢ X86.codeAt pc bs)
    (hstep : X86.Reaches cfg pc (X86.codeAt pc bs ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ x, ⌜φ x⌝ ∗ Φ x))
    (hperm : PreRest ⊢ P ∗ R)
    (hk : ∀ x, φ x → X86.Reaches cfg nextPc (ctx ∗ Φ x ∗ R) post) : X86.Reaches cfg pc (ctx ∗ PreRest) post :=
  step_ctx hcode hstep hperm (X86.Reaches.exists_in_ctx fun x => X86.Reaches.pure_in_ctx (hk x))

public theorem pure_right_elim {φ : Prop} {cfg : RunCfg} {pc : BitVec 64} {ctx R : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} (h : φ → X86.Reaches cfg pc (ctx ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ ⌜φ⌝ ∗ R) post := by
  refine X86.Reaches.mono_pre (by rw [X86.sepConj_comm ctx, X86.sepConj_assoc, X86.sepConj_comm R ctx]; exact X86.Entails.refl _) (X86.reaches_pure_elim h)

public theorem stackBytes_bounds_ctx {cfg : RunCfg} {pc sp : BitVec 64} {ctx PreRest R : X86.SepProp}
    {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hperm : PreRest ⊢ X86.stackBytes sp cap ∗ R)
    (hk : cap ≤ sp.toNat → cap ≤ 2 ^ 64 → X86.Reaches cfg pc (ctx ∗ X86.stackBytes sp cap ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_right ctx hperm)
    (by sep_perm : _ ⊢ X86.stackBytes sp cap ∗ (ctx ∗ R))) ?_
  exact reaches_stackBytes_bounds fun h1 h2 => X86.Reaches.mono_pre (by sep_perm) (hk h1 h2)

public theorem split_stackBytes_ctx {cfg : RunCfg} {pc sp : BitVec 64} {ctx PreRest R : X86.SepProp}
    {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hperm : PreRest ⊢ X86.stackBytes sp cap ∗ R)
    (hk : X86.Reaches cfg pc (ctx ∗ X86.stackBytes (sp - 8#64) (cap - 8) ∗ X86.ptsToUninit (sp - 8#64) 8 ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_right ctx hperm)
    (by sep_perm : _ ⊢ X86.stackBytes sp cap ∗ (ctx ∗ R))) ?_
  exact split_stackBytes_pre h8 h264 (X86.Reaches.mono_pre (by sep_perm) hk)

public theorem reclaim_slot_ctx {cfg : RunCfg} {pc sp v : BitVec 64} {ctx PreRest R : X86.SepProp}
    {rb : X86Regs} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hperm : PreRest ⊢ X86.stackBytes (sp - 8#64) (cap - 8) ∗ X86.ptsToU64 (sp - 8#64) .full v ∗ R)
    (hk : X86.Reaches cfg pc (ctx ∗ X86.regsOwn rb ∗ X86.stackBytes sp cap ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right ctx (X86.sepConj_mono_right _ hperm)) ?_
  exact reclaim_pushed_slot h8 h264
    (by sep_perm : _ ⊢ (X86.stackBytes (sp - 8#64) (cap - 8) ∗ X86.ptsToU64 (sp - 8#64) .full v) ∗ (ctx ∗ X86.regsOwn rb ∗ R))
    (X86.Reaches.mono_pre (by sep_perm) hk)

public theorem rflags_df_setRFlags (rb : X86Regs) (rf : RFlags) : (rb.setRFlags rf).rflags.df = rf.df := rfl
public theorem rflags_df_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl
public theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl
public theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl
public theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := rfl

public theorem abstr_regs {cfg : RunCfg} {pc : BitVec 64} {C F : X86.SepProp} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp}
    (hk : ∀ rb' : X86Regs, rb' = rb → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rb ∗ F) post :=
  hk rb rfl

public theorem state_readReg64 {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb) (r : Reg64) :
    s.readReg64 r = rb.readReg64 r := by rw [← hrb]; rfl

private theorem readReg64_afterSyscall_rax (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rax = ret := rfl

private theorem readReg64_afterSyscall_other (rb : X86Regs) (rcx' r11' ret : BitVec 64) {r : Reg64}
    (h1 : r ≠ .rax) (h2 : r ≠ .rcx) (h3 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

public theorem step_test32_eax_zero {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hrax : rb.readReg64 .rax = 0#64) :
    X86.Reaches cfg pc (X86.codeAt pc [0x85#8, 0xc0#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ rb', ⌜X86Regs.agreeExcept 0#16 { af := true }
          (rb.setRFlags (computeLogicFlags .D32 0#64 rb.rflags.df).1) rb'⌝ ∗ X86.regsOwn rb') := by
  refine X86.reaches_step_pure (nextPc := pc + 2#64) (inst := .test .D32 (.reg .rax) (.reg .rax))
    (rb' := rb.setRFlags (computeLogicFlags .D32 0#64 rb.rflags.df).1) (ug := 0#16) (uf := { af := true })
    hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  have hsrax : s.regs.get .rax = 0#64 := by
    rw [show s.regs.get .rax = (X86Regs.ofState s).readReg64 .rax from rfl, hrb, hrax]
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, CpuState.readReg32, opSizeMask]
  rw [hsrax, show (BitVec.zeroExtend 64 ((0#64 : BitVec 64).truncate 32) &&&
    BitVec.zeroExtend 64 ((0#64 : BitVec 64).truncate 32) &&& 0xffffffff#64) = 0#64 by decide, hrip]
  exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Generic 64-bit memory store (`mov QWORD PTR [addr], src`) inside `CodeAtomLoaded` on an unrelocated slice. -/
public theorem step_atom_st64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)} {addr : MemAddr} {src : Operand}
    {va val : BitVec 64} {oldBs : List (BitVec 8)} {rb : X86Regs} {PreRest F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len)
    (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.mov .Q64 (.mem addr) src, sub.length))
    (holdLen : oldBs.length = 8)
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = va)
    (hsrc : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s .Q64 src sub.length = .ok val)
    (hperm : PreRest ⊢ X86.ptsTo va .full oldBs ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ X86.ptsToU64 va .full val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  have hlen8 : (AsmCore.leBytes64 val).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length]; decide
  refine X86.Reaches.step_mem_write_ptsTo_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
    (bsNew := AsmCore.leBytes64 val) (hext _) hc hp h15 hdec (by simp [holdLen, AtomSep.Pure.leBytes64_length])
    (rb' := rb) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcw _ _ => by
      have ha := haddr s hrb; have hs := hsrc s hrb
      simp only [AtomSep.Pure.leBytes64_length] at hcw
      have hres : X86.execInstPure (.mov .Q64 (.mem addr) src) sub.length s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes va (AsmCore.leBytes64 val))).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))) := by
        dsimp only [execInstPure, execInstWithSvc, writeRmOperand, writeOpSize, OpSize.bytes]
        rw [hs, ha, hcw]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes,
          hrip, bv64_add_ofNat, hl]
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, fun a => mem_writeBytes_perm _ _ _ a,
        fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen8,
        fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hk)

/-- Generic 32-bit memory store (`mov DWORD PTR [addr], src`) inside `CodeAtomLoaded` on an unrelocated slice. -/
private theorem step_atom_st32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off len : Nat} {sub : List (BitVec 8)} {addr : MemAddr} {src : Operand}
    {va : BitVec 64} {val : BitVec 32} {oldBs : List (BitVec 8)} {rb : X86Regs} {PreRest F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off len = true) (hoff : off + len ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len)
    (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.mov .D32 (.mem addr) src, sub.length))
    (holdLen : oldBs.length = 4)
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = va)
    (hsrc : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s .D32 src sub.length = .ok (val.zeroExtend 64))
    (hperm : PreRest ⊢ X86.ptsTo va .full oldBs ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ X86.ptsToU32 va .full val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  have hlen4 : (AsmCore.leBytes32 val).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes32_length]; decide
  refine X86.Reaches.step_mem_write_ptsTo_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))
    (bsNew := AsmCore.leBytes32 val) (hext _) hc hp h15 hdec (by simp [holdLen, AtomSep.Pure.leBytes32_length])
    (rb' := rb) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcw _ _ => by
      have ha := haddr s hrb; have hs := hsrc s hrb
      simp only [AtomSep.Pure.leBytes32_length] at hcw
      have htr : (val.zeroExtend 64).truncate 32 = val := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 32 (BitVec.setWidth 64 val)).getLsbD i = _; simp [hi]
      have hres : X86.execInstPure (.mov .D32 (.mem addr) src) sub.length s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes va (AsmCore.leBytes32 val))).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + len))) := by
        dsimp only [execInstPure, execInstWithSvc, writeRmOperand, writeOpSize, OpSize.bytes]
        rw [hs, ha, hcw]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr,
          mem_write32_eq_writeBytes, hrip, bv64_add_ofNat, hl]
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, fun a => mem_writeBytes_perm _ _ _ a,
        fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen4,
        fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact hk)

public theorem read64_of_leBytes64_tls {m : X86.Memory} {va val : BitVec 64}
    (hbytes : ∀ i (hi : i < (AsmCore.leBytes64 val).length),
      m.read8 (va + BitVec.ofNat 64 i) = (AsmCore.leBytes64 val)[i]'hi) :
    m.read64 va = val := by
  have hrl : (AsmCore.leBytes64 val).length = 8 := rfl
  have h0 := hbytes 0 (by rw [hrl]; decide); have h1 := hbytes 1 (by rw [hrl]; decide)
  have h2 := hbytes 2 (by rw [hrl]; decide); have h3 := hbytes 3 (by rw [hrl]; decide)
  have h4 := hbytes 4 (by rw [hrl]; decide); have h5 := hbytes 5 (by rw [hrl]; decide)
  have h6 := hbytes 6 (by rw [hrl]; decide); have h7 := hbytes 7 (by rw [hrl]; decide)
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c8 : i < 8
  · simp [c8]
  · by_cases c16 : i < 16
    · simp [c8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c24 : i < 24
      · simp [c8, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · by_cases c32 : i < 32
        · simp [c8, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c40 : i < 40
          · simp [c8, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c48 : i < 48
            · simp [c8, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c56 : i < 56
              · simp [c8, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c8, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

/-- Relocated PC32 RIP-relative 64-bit load (`mov dst, [rip+disp]`) directly from `CodeAtomLoaded`. -/
public theorem step_reloc_ld64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off vaOff : Nat} {pre : List (BitVec 8)} {dst : Reg64} {q : Dfrac} {val : BitVec 64}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoffPre : off + pre.length = r.offset) (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre) (hbnd : r.offset + 4 ≤ atom.bytes.length)
    (hlen15 : pre.length + 4 ≤ 15)
    (hadd : (4#64 : BitVec 64) + BitVec.ofInt 64 r.addend = BitVec.ofNat 64 vaOff)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3]) =
        some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }),
          pre.length + 4))
    (hperm : PreRest ⊢ X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst val) ∗
        X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hcode := codeAtomLoaded_reloc_insn (pl := pl) (suf := []) hmem (Or.inl hkind) hnotls hoffPre hnoPre heqPre
    (fun h => absurd rfl h) (by simp) (by simpa using hbnd) (by simpa using hlen15)
  simp only [List.append_nil, hkind] at hcode
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (by sep_perm : _ ⊢
        ⌜X86.Obj.relocInRange .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        (CodeAtomLoaded atom pl ∗
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend) ∗
          X86.regsOwn rb ∗ X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)))) ?_
  refine X86.reaches_pure_elim fun hin => ?_
  let pcR := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
  let rbs := patchCodeRelocBytes .pc32 pcR (pl.codeTargetBase r.target) r.addend
  rcases hrbs : rbs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (have hl : rbs.length = 4 := rfl; simp only [hrbs, List.length_nil, List.length_cons] at hl; omega) | skip
  have hlen : (pre ++ [b0, b1, b2, b3]).length = pre.length + 4 := by simp
  have hva : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
    have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) = pcR + 4#64 := by
      dsimp [pcR]; rw [bv64_add_ofNat, ← hoffPre, show off + (pre.length + 4) = off + pre.length + 4 by omega,
        ← bv64_add_ofNat]
    rw [hpc, ← hrbs]; exact pc32_target_eq hin hadd
  rw [show patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = [b0, b1, b2, b3] from hrbs]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) ∗ X86.regsOwn rb ∗
    X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ _) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
    (hext _) (X86.Entails.refl _) (by omega) (by omega) (by rw [hlen]; exact hdec b0 b1 b2 b3)
    (rb' := rb.writeReg64 dst val) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha : X86.evalAddr s { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }
          (pre ++ [b0, b1, b2, b3]).length = pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
        simp only [X86.evalAddr, X86.evalEffectiveOffset, ↓reduceIte, hrip, hlen]; exact hva
      have hrl : (AsmCore.leBytes64 val).length = 8 := AtomSep.Pure.leBytes64_length val
      rw [hrl] at hcr
      dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
      rw [ha, hcr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read64_of_leBytes64_tls hbytes,
        hrip, hlen, bv64_add_ofNat, show off + (pre.length + 4) = off + pre.length + 4 by omega]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
        (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 dst val) ∗
          X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) ∗ _)
        (X86.sepConj_elim_left _ _)) hk)

/-- Relocated PC32 RIP-relative store (64-bit / 32-bit / 8-bit) directly from `CodeAtomLoaded`. -/
public theorem step_reloc_st {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off vaOff : Nat} {pre suf oldBs newBs : List (BitVec 8)} {sz : OpSize} {src : Operand}
    {val : BitVec 64} {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hnoSuf : sliceHasNoReloc atom.relocs (r.offset + 4) suf.length = true)
    (heqSuf : (atom.bytes.drop (r.offset + 4)).take suf.length = suf)
    (hbnd : r.offset + 4 + suf.length ≤ atom.bytes.length)
    (hlen15 : pre.length + 4 + suf.length ≤ 15)
    (hadd : BitVec.ofNat 64 (4 + suf.length) + BitVec.ofInt 64 r.addend = BitVec.ofNat 64 vaOff)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3] ++ suf) =
        some (.mov sz (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) src,
          pre.length + 4 + suf.length))
    (holdLen : oldBs.length = sz.bytes) (hnewLen : newBs.length = sz.bytes)
    (hsrc : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s sz src (pre.length + 4 + suf.length) = .ok val)
    (hwr : ∀ m : X86.Memory,
      m.canWrite (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) sz.bytes = true →
      X86.writeOpSize m sz (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) val =
        some (m.writeBytes (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) newBs))
    (hperm : PreRest ⊢ X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full oldBs ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4 + suf.length))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗
        X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full newBs ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hcode := codeAtomLoaded_reloc_insn (pl := pl) hmem (Or.inl hkind) hnotls hoffPre hnoPre heqPre
    (fun _ => hnoSuf) heqSuf hbnd hlen15
  simp only [hkind] at hcode
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (by sep_perm : _ ⊢
        ⌜X86.Obj.relocInRange .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        (CodeAtomLoaded atom pl ∗
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend ++ suf) ∗
          X86.regsOwn rb ∗ X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full oldBs ∗ F)))) ?_
  refine X86.reaches_pure_elim fun hin => ?_
  let pcR := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
  let rbs := patchCodeRelocBytes .pc32 pcR (pl.codeTargetBase r.target) r.addend
  rcases hrbs : rbs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (have hl : rbs.length = 4 := rfl; simp only [hrbs, List.length_nil, List.length_cons] at hl; omega) | skip
  have hlen : (pre ++ [b0, b1, b2, b3] ++ suf).length = pre.length + 4 + suf.length := by simp; omega
  have hva : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4 + suf.length) +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
    have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4 + suf.length) =
        pcR + BitVec.ofNat 64 (4 + suf.length) := by
      dsimp [pcR]; rw [bv64_add_ofNat, bv64_add_ofNat, ← hoffPre, show off + (pre.length + 4 + suf.length) = off + pre.length + (4 + suf.length) by omega]
    rw [hpc, ← hrbs]; exact pc32_target_eq hin hadd
  have hlen16 : newBs.length ≤ 2 ^ 64 := by cases sz <;> simp [OpSize.bytes] at hnewLen <;> omega
  rw [show patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = [b0, b1, b2, b3] from hrbs]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3] ++ suf) ∗ X86.regsOwn rb ∗
    X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full oldBs ∗ _) ?_
  refine X86.Reaches.step_mem_write_ptsTo_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4 + suf.length))
    (bsNew := newBs) (hext _) (X86.Entails.refl _) (by omega) (by omega) (by rw [hlen]; exact hdec b0 b1 b2 b3)
    (by omega) (rb' := rb) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcw _ _ => by
      have ha : X86.evalAddr s { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }
          (pre ++ [b0, b1, b2, b3] ++ suf).length = pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
        simp only [X86.evalAddr, X86.evalEffectiveOffset, ↓reduceIte, hrip, hlen]; exact hva
      rw [hnewLen] at hcw
      have hres : X86.execInstPure (.mov sz (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) src)
            (pre ++ [b0, b1, b2, b3] ++ suf).length s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) newBs)).setRip
            (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4 + suf.length))) := by
        dsimp only [execInstPure, execInstWithSvc, writeRmOperand]
        rw [hlen, hsrc s hrb, ← hlen, ha]; dsimp only
        rw [hwr s.mem hcw, hrip, hlen, bv64_add_ofNat,
          show off + (pre.length + 4 + suf.length) = off + pre.length + 4 + suf.length by omega]
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, by rw [← hrb]; rfl, fun a => mem_writeBytes_perm _ _ _ a,
        fun a => mem_writeBytes_anon _ _ _ a, mem_writeBytes_in _ _ _ hlen16,
        fun a hout => mem_writeBytes_cells_out _ _ _ hlen16 hout, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
        (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗
          X86.ptsTo (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) .full newBs ∗ F) ∗ _)
        (X86.sepConj_elim_left _ _)) hk)

/-- Relocated PLT32 `call rel32` to any `FnSpecAt` directly from `CodeAtomLoaded`. -/
public theorem step_reloc_call {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off cap : Nat} {calleeCtx PreRest F : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .plt32) (hadd : r.addend = -4)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoff : off + 1 = r.offset) (hno : sliceHasNoReloc atom.relocs off 1 = true)
    (heq : (atom.bytes.drop off).take 1 = [0xe8#8]) (hbnd : r.offset + 4 ≤ atom.bytes.length)
    (hcc : fnSpec.cc = sysv6Cc) (halign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hrsp8 : 8 ≤ (rb.readReg64 .rsp).toNat) (hdf : rb.rflags.df = false) (hcap : fnSpec.stackNeed + 8 ≤ cap)
    (hcallee : FnSpecAt cfg (pl.codeTargetBase r.target) calleeCtx fnSpec)
    (hperm : PreRest ⊢ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
      X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs sysv6Cc rb) ∗ F)
    (hk : ∀ rb' : X86Regs, rb'.readReg64 .rsp = rb.readReg64 .rsp →
      SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb' →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5))
        (CodeAtomLoaded atom pl ∗ X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗
          tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ calleeCtx ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hcode := codeAtomLoaded_reloc_insn (pl := pl) (pre := [0xe8#8]) (suf := []) hmem (Or.inr hkind) hnotls hoff hno heq
    (fun h => absurd rfl h) (by simp) (by simpa using hbnd) (by decide)
  simp only [List.append_nil, hkind, hadd] at hcode
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (by sep_perm : _ ⊢
        ⌜X86.Obj.relocInRange .plt32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (-4) = true⌝ ∗
        (CodeAtomLoaded atom pl ∗
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ([0xe8#8] ++ patchCodeRelocBytes .plt32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (-4)) ∗
          calleeCtx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.pre (readCallConvArgs sysv6Cc rb) ∗ F)))) ?_
  refine X86.reaches_pure_elim fun hin => ?_
  let pcR := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
  let rbs := patchCodeRelocBytes .plt32 pcR (pl.codeTargetBase r.target) (-4)
  rcases hrbs : rbs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (have hl : rbs.length = 4 := rfl; simp only [hrbs, List.length_nil, List.length_cons] at hl; omega) | skip
  have htgt : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3]).length +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.codeTargetBase r.target := by
    have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 5 = pcR + 4#64 := by
      dsimp [pcR]; rw [bv64_add_ofNat, ← hoff, show off + 5 = off + 1 + 4 by omega, ← bv64_add_ofNat]
    simp only [List.length_cons, List.length_nil]
    rw [hpc, ← hrbs]; exact plt32_target_eq hin
  rw [show patchCodeRelocBytes .plt32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (-4) = [b0, b1, b2, b3] from hrbs]
  have hCall := FnSpecAt.call_rel (runCfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := calleeCtx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    (hcc ▸ rsp_not_in_sysv6Cc_argLocs) halign hrsp8 hdf hcap (by rw [htgt]; exact hcallee)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat, hcc] at hCall
  have hditDup : x86V4Arch.ditInv fnSpec.lm ⊢ x86V4Arch.ditInv fnSpec.lm ∗ x86V4Arch.ditInv fnSpec.lm := by
    cases fnSpec.lm <;> dsimp [x86V4Arch, x86V4ArchWith] <;> exact X86.Entails.of_eq (X86.pers_dup _)
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ x86V4Arch.ditInv fnSpec.lm ∗ _)
    (X86.sepConj_mono_left _ hditDup)) ?_
  refine reaches_bind_exists_pure hCall (by sep_perm) fun rb' ⟨hrsp', hpres'⟩ => ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
    (CodeAtomLoaded atom pl ∗ X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗
      tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗ F) ∗ _)
    (X86.sepConj_elim_left _ _)) (hk rb' hrsp' hpres')

/-- Finish a SysV `FnSpecAt` leaf at `ret` (`0xc3`). -/
public theorem step_atom_ret_finish {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off cap : Nat} {retAddr : BitVec 64} {rb0 rb : X86Regs} {PostRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off 1 = true) (hoff : off + 1 ≤ atom.bytes.length)
    (hsub : (atom.bytes.drop off).take 1 = [0xc3#8])
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rb.readReg64 .rax)]⌝ ∗ PostRes)) := by
  have hc := codeAtomLoaded_noReloc_sub (pl := pl) hno hoff hsub
  unfold X86.retSlot
  have hret := X86.step_ret (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (rb := rb) (retAddr := retAddr) (q := .full) (hext _)
  dsimp only at hret; rw [hrsp] at hret
  refine step_bind hc hret (by sep_perm) ?_
  refine X86.Reaches.mono_pre ?_ (X86.reaches_refl cfg retAddr _)
  let rb' := rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)
  have hpres : SysvPreserved sysv6Cc rb0 rb' :=
    sysvPreserved_of_same_calleeSaved rfl hdf hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2
  have hrets : readCallConvRets sysv6Cc rb' = [.int .w64 (rb.readReg64 .rax)] := by
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, rb', readReg64_writeReg64_of_ne]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (X86.regsOwn rb' ∗ X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ PostRes) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.Entails.trans
    (X86.pure_sepConj_intro_left hpres (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left hrets (X86.Entails.refl _))))))
    (X86.sepExists_intro (fun rb' =>
      ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rb.readReg64 .rax)]⌝ ∗ PostRes) rb')

/-! ## 2b. One-Line Parametric Decodes for Relocated Instructions -/

private theorem decode_mov_rip8_imm1 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8] =
      some (.mov .B8 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.imm 1#64), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rax_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rcx_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rcx) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rsi_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rsi) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_r15_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x8b#8, 0x3d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r15) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_r9d_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x44#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .r9) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_sub_r14_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x2b#8, 0x35#8, b0, b1, b2, b3] =
      some (.alu .sub .Q64 (.reg .r14) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_rax (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rax), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_rcx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rcx), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_rdx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x15#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rdx), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_rsi (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x89#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .rsi), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_r14 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x89#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.reg .r14), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

public theorem decode_mov_rip64_imm8 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0x08#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }) (.imm 8#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_rbx_a8_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { base := some .rbx, disp := 0xa8#64 })
        (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

/-! ## 3. `__init_tp` & `__copy_tls` -/

/-- Contract for `__init_tp(tp)`: installs `FS.base := tp`, freezes `TlsSelfPtr tp`,
    initializes `errno` and thread descriptor fields, and returns `0#64` in `rax`. -/
@[expose] public def initTpFnSpec (pl : LinkPlacement) (tp oldFs sysinfoVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.fsBaseOwn oldFs ∗
          X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
          X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
          X86.ptsTo tp .full (List.replicate 8 0#8) ∗
          X86.ptsTo (tp + 0x10#64) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (tp + 0x18#64) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (tp + 0x20#64) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (tp + 0x30#64) .full (List.replicate 4 0#8) ∗
          X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
          X86.ptsTo (tp + 0x38#64) .full (List.replicate 4 0#8) ∗
          X86.ptsTo (tp + 0x88#64) .full (List.replicate 8 0#8) ∗
          X86.ptsTo (tp + 0xa8#64) .full (List.replicate 8 0#8)
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp ∗ ErrnoOwn tp }

/-- Standalone `mov QWORD PTR [rbx+0xa8], imm` step via `step_mov_mem64_imm_uninit`. -/
private theorem step_st64_rbx_a8_imm {cfg : RunCfg} {pc va cv : BitVec 64} {bs : List (BitVec 8)}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : cfg.prog.externAt? pc = none) (hlen : bs.length = 11)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some .rbx, disp := 0xa8#64 }) (.imm cv), 11))
    (hrbx : rb.readReg64 .rbx = va)
    (hk : X86.Reaches cfg (pc + 11#64)
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (va + 0xa8#64) .full cv ∗ F) post) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo (va + 0xa8#64) .full (List.replicate 8 0#8) ∗ F) post := by
  have hst := step_mov_mem64_imm_uninit (cfg := cfg) (pc := pc) (disp := 0xa8#64) (imm := cv)
    (bs := bs) (base := .rbx) (rb := rb) hext (by omega) (by omega) (by rw [hlen]; exact hdec)
  simp only [hrbx, hlen] at hst
  refine X86.Reaches.bupd_left (X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsTo (va + 0xa8#64) .full (List.replicate 8 0#8) ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit (va + 0xa8#64) (List.replicate 8 0#8)))
      (X86.bupd_frame_r _ _))) ?_
  refine X86.Reaches.mono_pre (by sep_perm)
    (X86.Reaches.step_code_in_ctx (ctx := X86.codeAt pc bs) (X86.Entails.refl _)
      hst (X86.Reaches.mono_pre (by sep_perm) hk))

/-- Middle segment of `__init_tp` (`0x11..0x69`): tests `eax == 0`, marks `__libc`, writes
    thread-descriptor fields and calls `set_tid_address`, returning `eax = 0` at `0x69`. -/
private theorem init_tp_mid {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hlibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hsysDef : pl.isUndefWeakTarget (.sym "__sysinfo" false) = false)
    {tp sysinfoVal : BitVec 64} {rb6 : X86Regs} {Frame : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hrax6 : rb6.readReg64 .rax = 0#64) (hrbx6 : rb6.readReg64 .rbx = tp) (hdf6 : rb6.rflags.df = false)
    (hk : ∀ rb13 : X86Regs,
      rb13.readReg64 .rax = 0#64 → rb13.readReg64 .rsp = rb6.readReg64 .rsp →
      rb13.readReg64 .r12 = rb6.readReg64 .r12 → rb13.readReg64 .r13 = rb6.readReg64 .r13 →
      rb13.readReg64 .r14 = rb6.readReg64 .r14 → rb13.readReg64 .r15 = rb6.readReg64 .r15 →
      rb13.rflags.df = false →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x69)
        (CodeAtomLoaded init_tpAtom pl ∗ X86.regsOwn rb13 ∗ Frame) post) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x11)
      (CodeAtomLoaded init_tpAtom pl ∗ X86.regsOwn rb6 ∗
        X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
        X86.ptsTo (tp + 0x10#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (tp + 0x18#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (tp + 0x20#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (tp + 0x30#64) .full (List.replicate 4 0#8) ∗
        X86.ptsTo (tp + 0x38#64) .full (List.replicate 4 0#8) ∗
        X86.ptsTo (tp + 0x88#64) .full (List.replicate 8 0#8) ∗
        X86.ptsTo (tp + 0xa8#64) .full (List.replicate 8 0#8) ∗
        Frame) post := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tpAtom.id
  have hnotls : ∀ r' ∈ init_tpAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
  have h112 : init_tpAtom.bytes.length = 112 := rfl
  -- 0x11: test eax, eax; 0x13: js 0x64 (not taken); 0x15: jne 0x1e (not taken)
  have hTest := step_test32_eax_zero (cfg := cfg) (pc := base + BitVec.ofNat 64 0x11) (rb := rb6) (hext _) hrax6
  rw [bv64_add_ofNat base 0x11 2] at hTest
  refine step_ctx_exists (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x11) (len := 2) (by decide) (by omega) (by decide))
    hTest (by sep_perm) fun rb7 hag7 => ?_
  have hzf7 : rb7.rflags.zf = true := (hag7.2.2.1.2.2.2.1 (by decide)).symm
  have hsf7 : rb7.rflags.sf = false := (hag7.2.2.1.2.2.2.2.1 (by decide)).symm
  have hr7 : ∀ r, rb7.readReg64 r = rb6.readReg64 r := fun r => (hag7.1 r (by cases r <;> decide)).symm
  have hdf7 : rb7.rflags.df = false := (hag7.2.2.1.2.2.2.2.2.2).symm.trans hdf6
  have hJs := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x13) (bs := [0x78#8, 0x4f#8])
    (cc := .s) (disp := 0x4f#64) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat, X86.evalCond, hsf7, Bool.false_eq_true, ↓reduceIte] at hJs
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x13) (len := 2) (by decide) (by omega) (by decide))
    hJs (by sep_perm) ?_
  have hJne := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x15) (bs := [0x75#8, 0x07#8])
    (cc := .ne) (disp := 7#64) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat, X86.evalCond, hzf7, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hJne
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x15) (len := 2) (by decide) (by omega) (by decide))
    hJne (by sep_perm) ?_
  -- 0x17: mov BYTE PTR [__libc], 1 (write and drop)
  have hlibcTgt : pl.codeTargetBase (.sym "__libc" false) + BitVec.ofNat 64 0 = pl.symAddr "__libc" := by
    unfold LinkPlacement.codeTargetBase LinkPlacement.targetBase; simp [hlibcDef, BitVec.add_zero]
  refine step_reloc_st (atom := init_tpAtom) (r := { offset := 0x19, kind := .pc32, target := .sym "__libc" false, addend := -5 })
    (off := 0x17) (vaOff := 0) (pre := [0xc6#8, 0x05#8]) (suf := [0x01#8]) (sz := .B8) (src := .imm 1#64) (val := 1#64)
    (oldBs := List.replicate 1 0#8) (newBs := [1#8])
    hext (by decide) rfl hnotls rfl (by decide) (by decide) (by decide) (by decide) (by dsimp; omega) (by decide) (by decide)
    decode_mov_rip8_imm1 rfl rfl (fun s _ => rfl)
    (fun m hcw => by
      dsimp only [writeOpSize, OpSize.bytes] at hcw ⊢; rw [hcw]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.write8, AsmCore.Mem.writeBytes, BitVec.add_zero]; rfl)
    (by rw [hlibcTgt]; exact X86.Entails.refl _) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x1e: mov DWORD PTR [rbx+0x38], 2 (write and drop)
  refine step_atom_st32 (atom := init_tpAtom) (off := 0x1e) (len := 7) (sub := [0xc7#8, 0x43#8, 0x38#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (addr := { base := some .rbx, disp := 0x38#64 }) (src := .imm 2#64) (va := tp + 0x38#64) (val := 2#32)
    (oldBs := List.replicate 4 0#8)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hr7 .rbx, hrbx6])
    (fun s _ => rfl) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x25: mov eax, 0xda; 0x2a: mov edi, __thread_list_lock (abs32); 0x2f: syscall (set_tid_address)
  have hMovNr := step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x25)
    (bs := [0xb8#8, 0xda#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 0xda#64) (rb := rb7)
    (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hMovNr
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x25) (len := 5) (by decide) (by omega) (by decide))
    hMovNr (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rax ((0xda#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _
      (codeAtomLoaded_any4_insn (atom := init_tpAtom) (pl := pl) (off := 0x2a) (pre := [0xbf#8]) (by decide) (by decide) (by simp [h112]) (by decide))))
      (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)))) ?_
  refine X86.Reaches.exists_in_ctx fun i0 => X86.Reaches.exists_in_ctx fun i1 =>
    X86.Reaches.exists_in_ctx fun i2 => X86.Reaches.exists_in_ctx fun i3 => ?_
  let iv := (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).zeroExtend 64
  have hMovDi := step_mov_reg32_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x2a)
    (bs := [0xbf#8, i0, i1, i2, i3]) (dst := .rdi) (imm := iv) (rb := rb8)
    (hext _) (by simp) (by simp) (decode_mov_edi_imm32 i0 i1 i2 i3)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hMovDi
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (by rw [X86.sepConj_comm (CodeAtomLoaded init_tpAtom pl), X86.sepConj_assoc])) ?_
  refine step_ctx (X86.Entails.refl _) hMovDi (by rw [X86.sepConj_assoc]; exact X86.Entails.refl _) ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.of_eq (by rw [X86.sepConj_comm _ (CodeAtomLoaded init_tpAtom pl), ← X86.sepConj_assoc (X86.regsOwn _), X86.sepConj_comm (X86.regsOwn _), X86.sepConj_assoc]))) ?_
  let rb9 := rb8.writeReg64 .rdi ((iv.truncate 32).zeroExtend 64)
  have hSys := X86.Reaches.step_syscall_set_tid_address (onExit := onExit) (oom := oom) (onFault := onFault)
    (pc := base + BitVec.ofNat 64 0x2f) (rb := rb9)
    (by show rb9.readReg64 .rax = __NR_set_tid_address; simp [rb9, rb8, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; rfl)
  rw [bv64_add_ofNat base 0x2f 2] at hSys
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x2f) (len := 2) (by decide) (by omega) (by decide))
    hSys (by sep_perm) ?_
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb10 := X86.Reaches.afterSyscallRegs rb9 rcx' r11' AsmCore.SIM_TID
  have hrbx10 : rb10.readReg64 .rbx = tp := by
    rw [readReg64_afterSyscall_other _ _ _ _ (by decide) (by decide) (by decide)]
    simp [rb9, rb8, readReg64_writeReg64_of_ne, hr7 .rbx, hrbx6]
  -- 0x31: mov DWORD PTR [rbx+0x30], eax (write and drop)
  refine step_atom_st32 (atom := init_tpAtom) (off := 0x31) (len := 3) (sub := [0x89#8, 0x43#8, 0x30#8])
    (addr := { base := some .rbx, disp := 0x30#64 }) (src := .reg .rax) (va := tp + 0x30#64) (val := AsmCore.SIM_TID.truncate 32)
    (oldBs := List.replicate 4 0#8) (rb := rb10)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hrbx10])
    (fun s hrb => by
      dsimp only [X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32]
      have hsrax : s.regs.get .rax = AsmCore.SIM_TID := by
        rw [show s.regs.get .rax = (X86Regs.ofState s).readReg64 .rax from rfl, hrb]
        exact readReg64_afterSyscall_rax _ _ _ _
      rw [hsrax]) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x34: mov QWORD PTR [rbx+0xa8], __libc+56 (abs32s, write and drop)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _
      (codeAtomLoaded_any4_insn (atom := init_tpAtom) (pl := pl) (off := 0x34)
        (pre := [0x48#8, 0xc7#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8]) (by decide) (by decide) (by simp [h112]) (by decide))))
      (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)))) ?_
  refine X86.Reaches.exists_in_ctx fun c0 => X86.Reaches.exists_in_ctx fun c1 =>
    X86.Reaches.exists_in_ctx fun c2 => X86.Reaches.exists_in_ctx fun c3 => ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (by sep_perm : _ ⊢ X86.ptsTo (tp + 0xa8#64) .full (List.replicate 8 0#8) ∗ _)))) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (by
    rw [X86.sepConj_comm (CodeAtomLoaded init_tpAtom pl), X86.sepConj_assoc, X86.sepConj_assoc, X86.sepConj_assoc])) ?_
  refine step_st64_rbx_a8_imm (hext _) rfl (decode_mov_rbx_a8_imm32s c0 c1 c2 c3) hrbx10 ?_
  rw [show pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 (0x31 + 3) + 11#64 = base + BitVec.ofNat 64 0x3f by
    dsimp only [base]; rw [bv64_add_ofNat]]
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))
      (X86.Entails.of_eq (by
        rw [X86.sepConj_comm _ (CodeAtomLoaded init_tpAtom pl), ← X86.sepConj_assoc (X86.regsOwn rb10),
          X86.sepConj_comm (X86.regsOwn rb10), X86.sepConj_assoc])))) ?_
  -- 0x3f: lea rax, [rbx+0x88]; 0x46: mov [rbx+0x88], rax (write and drop)
  have hLea := step_lea_baseDisp (cfg := cfg) (pc := base + BitVec.ofNat 64 0x3f)
    (bs := [0x48#8, 0x8d#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .rbx) (disp := 0x88#64) (rb := rb10)
    (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hLea
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x3f) (len := 7) (by decide) (by omega) (by decide))
    hLea (by sep_perm) ?_
  let rb11 := rb10.writeReg64 .rax (rb10.readReg64 .rbx + 0x88#64)
  refine step_atom_st64 (atom := init_tpAtom) (off := 0x46) (len := 7) (sub := [0x48#8, 0x89#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8])
    (addr := { base := some .rbx, disp := 0x88#64 }) (src := .reg .rax) (va := tp + 0x88#64) (val := tp + 0x88#64)
    (oldBs := List.replicate 8 0#8)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, readReg64_writeReg64_of_ne, hrbx10])
    (fun s hrb => by simp [X86.readOperand, X86.CpuState.readRegSize, state_readReg64 hrb, readReg64_writeReg64_self, hrbx10])
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x4d: mov rax, [__sysinfo] (load and drop)
  have hsysTgt : pl.codeTargetBase (.sym "__sysinfo" false) + BitVec.ofNat 64 0 = pl.symAddr "__sysinfo" := by
    unfold LinkPlacement.codeTargetBase LinkPlacement.targetBase; simp [hsysDef, BitVec.add_zero]
  refine step_reloc_ld64 (atom := init_tpAtom) (r := { offset := 0x50, kind := .pc32, target := .sym "__sysinfo" false, addend := -4 })
    (off := 0x4d) (vaOff := 0) (pre := [0x48#8, 0x8b#8, 0x05#8]) (dst := .rax) (q := .full) (val := sysinfoVal)
    hext (by decide) rfl hnotls rfl (by decide) (by decide) (by dsimp; omega) (by decide) (by decide) decode_mov_rax_rip64
    (by rw [hsysTgt]; sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x54: mov [rbx+0x20], rax; 0x58: mov [rbx+0x10], rbx; 0x5c: mov [rbx+0x18], rbx (each write and drop)
  let rb12 := rb11.writeReg64 .rax sysinfoVal
  have hrbx12 : rb12.readReg64 .rbx = tp := by simp [rb12, rb11, readReg64_writeReg64_of_ne, hrbx10]
  refine step_atom_st64 (atom := init_tpAtom) (off := 0x54) (len := 4) (sub := [0x48#8, 0x89#8, 0x43#8, 0x20#8])
    (addr := { base := some .rbx, disp := 0x20#64 }) (src := .reg .rax) (va := tp + 0x20#64) (val := sysinfoVal)
    (oldBs := List.replicate 8 0#8) (rb := rb12)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hrbx12])
    (fun s hrb => by simp [X86.readOperand, X86.CpuState.readRegSize, state_readReg64 hrb, rb12, readReg64_writeReg64_self])
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  refine step_atom_st64 (atom := init_tpAtom) (off := 0x58) (len := 4) (sub := [0x48#8, 0x89#8, 0x5b#8, 0x10#8])
    (addr := { base := some .rbx, disp := 0x10#64 }) (src := .reg .rbx) (va := tp + 0x10#64) (val := tp)
    (oldBs := List.replicate 8 0#8) (rb := rb12)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hrbx12])
    (fun s hrb => by simp [X86.readOperand, X86.CpuState.readRegSize, state_readReg64 hrb, hrbx12])
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  refine step_atom_st64 (atom := init_tpAtom) (off := 0x5c) (len := 4) (sub := [0x48#8, 0x89#8, 0x5b#8, 0x18#8])
    (addr := { base := some .rbx, disp := 0x18#64 }) (src := .reg .rbx) (va := tp + 0x18#64) (val := tp)
    (oldBs := List.replicate 8 0#8) (rb := rb12)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) rfl
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hrbx12])
    (fun s hrb => by simp [X86.readOperand, X86.CpuState.readRegSize, state_readReg64 hrb, hrbx12])
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  -- 0x60: xor eax, eax; 0x62: jmp 0x69
  have hXor := step_xor_reg32_self (cfg := cfg) (pc := base + BitVec.ofNat 64 0x60) (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb12)
    (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hXor
  refine step_ctx_exists (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x60) (len := 2) (by decide) (by omega) (by decide))
    hXor (by sep_perm) fun rb13 hag13 => ?_
  have hJmp := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x62) (bs := [0xeb#8, 0x05#8]) (disp := 5#64) (rb := rb13)
    (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hJmp
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x62) (len := 2) (by decide) (by omega) (by decide))
    hJmp (by sep_perm) ?_
  have hKeep : ∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rcx → r ≠ .r11 → rb13.readReg64 r = rb6.readReg64 r := by
    intro r h1 h2 h3 h4
    rw [agreeExcept_af_regs hag13, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
    dsimp only [rb12, rb11, rb10]
    rw [readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h1.symm,
      readReg64_afterSyscall_other _ _ _ _ h1 h3 h4]
    dsimp only [rb9, rb8]
    rw [readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h1.symm, hr7]
  refine hk rb13
    (by rw [agreeExcept_af_regs hag13, readReg64_setRFlags, readReg64_writeReg64_self])
    (hKeep .rsp (by decide) (by decide) (by decide) (by decide))
    (hKeep .r12 (by decide) (by decide) (by decide) (by decide))
    (hKeep .r13 (by decide) (by decide) (by decide) (by decide))
    (hKeep .r14 (by decide) (by decide) (by decide) (by decide))
    (hKeep .r15 (by decide) (by decide) (by decide) (by decide))
    (by rw [agreeExcept_af_df hag13]; exact hdf7)

/-- Proof of `__init_tp(tp)` (`init_tpAtom`, 112 B, 5 relocs). -/
public theorem init_tp_fnSpecAt {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hsta : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtomId)
    (hstaDef : pl.isUndefWeakTarget (.sym "__set_thread_area" false) = false)
    (hlibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hsysDef : pl.isUndefWeakTarget (.sym "__sysinfo" false) = false)
    (tp oldFs sysinfoVal : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr init_tpAtomId)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpFnSpec pl tp oldFs sysinfoVal) := by
  intro rb0 retAddr cap halign0 hdf0 hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tpAtom.id
  change X86.Reaches cfg base _ _
  dsimp only [FnSpecAt, initTpFnSpec, tlsRes, sysv6Cc, x86V4Arch, x86V4ArchWith]
  rw [readCallConvArgs_sysv6, X86.emp_sepConj, X86.emp_sepConj]; dsimp only
  -- Keep `ctxInit := CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl` outside `sep_perm`
  -- until `call __set_thread_area`, so `CodeAtomLoaded` is NEVER inside `PreRest`!
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    ⌜rb0.readReg64 .rdi = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine pure_right_elim fun ⟨hrdi0, htpVa⟩ => ?_
  refine stackBytes_bounds_ctx (sp := rb0.readReg64 .rsp) (cap := cap) (by sep_perm) fun hcapRsp hcap264 => ?_
  have hcap32 : 32 ≤ cap := by dsimp [initTpFnSpec] at hcap; omega
  have hnotls : ∀ r' ∈ init_tpAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
  have h112 : init_tpAtom.bytes.length = 112 := rfl
  -- Split 24 bytes of stack for push rbp, push rbx, push rax
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  refine split_stackBytes_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  have hcInit : ∀ {off len : Nat} {sub : List (BitVec 8)},
      sliceHasNoReloc init_tpAtom.relocs off len = true → off + len ≤ init_tpAtom.bytes.length →
      (init_tpAtom.bytes.drop off).take len = sub →
      CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ⊢
        X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun hno hoff hsub => X86.Entails.trans (X86.sepConj_elim_left _ _) (codeAtomLoaded_noReloc_sub hno hoff hsub)
  -- 0x00: push rbp; 0x01: mov rbp, rsp; 0x04: push rbx; 0x05: push rax; 0x06: mov rbx, rdi
  have hPushBp := X86.step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hPushBp
  refine step_ctx (by simpa [BitVec.add_zero] using hcInit (off := 0) (len := 1) (by decide) (by omega) (by decide))
    hPushBp (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64)
  have hMovBp := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 1) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hMovBp
  refine step_ctx (hcInit (off := 1) (len := 3) (by decide) (by omega) (by decide))
    hMovBp (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  have hPushBx := X86.step_push_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 4) (bs := [0x53#8]) (src := .rbx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hPushBx
  rw [show rb2.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 by simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rb2.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb2, rb1, readReg64_writeReg64_of_ne]] at hPushBx
  refine step_ctx (hcInit (off := 4) (len := 1) (by decide) (by omega) (by decide))
    hPushBx (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64 - 8#64)
  have hPushAx := X86.step_push_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 5) (bs := [0x50#8]) (src := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hPushAx
  rw [show rb3.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 by simp [rb3, readReg64_writeReg64_self]] at hPushAx
  refine step_ctx (hcInit (off := 5) (len := 1) (by decide) (by omega) (by decide))
    hPushAx (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64)
  have hMovBx := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 6) (bs := [0x48#8, 0x89#8, 0xfb#8])
    (dst := .rbx) (src := .rdi) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hMovBx
  refine step_ctx (hcInit (off := 6) (len := 3) (by decide) (by omega) (by decide))
    hMovBx (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rbx (rb4.readReg64 .rdi)
  have hrdi5 : rb5.readReg64 .rdi = tp := by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, hrdi0]
  have hrbx5 : rb5.readReg64 .rbx = tp := by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hrdi0]
  have hrsp5 : rb5.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 := by
    simp [rb5, rb4, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  -- 0x09: mov [rdi], rdi  (temporarily pull `CodeAtomLoaded set_thread_areaAtom pl` aside via `sepConj_assoc`)
  refine X86.Reaches.mono_pre (by
    rw [X86.sepConj_assoc (CodeAtomLoaded init_tpAtom pl), ← X86.sepConj_assoc (CodeAtomLoaded set_thread_areaAtom pl),
      X86.sepConj_comm (CodeAtomLoaded set_thread_areaAtom pl) (X86.regsOwn rb5),
      X86.sepConj_assoc (X86.regsOwn rb5)]
    exact X86.Entails.refl _) ?_
  refine step_atom_st64 (atom := init_tpAtom) (off := 9) (len := 3) (sub := [0x48#8, 0x89#8, 0x3f#8])
    (addr := { base := some .rdi }) (src := .reg .rdi) (va := tp) (val := tp) (oldBs := List.replicate 8 0#8) (rb := rb5)
    hext (by decide) (by omega) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by simp [X86.evalAddr, X86.evalEffectiveOffset, state_readReg64 hrb, hrdi5])
    (fun s hrb => by simp [X86.readOperand, X86.CpuState.readRegSize, state_readReg64 hrb, hrdi5])
    (by
      refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.ptsTo tp .full (List.replicate 8 0#8) ∗ _)) ?_
      rw [← X86.sepConj_assoc, X86.sepConj_comm (CodeAtomLoaded set_thread_areaAtom pl), X86.sepConj_assoc]
      exact X86.Entails.refl _) ?_
  -- Freeze `ptsToU64 tp .full tp` into persistent `TlsSelfPtr tp` (right at position 3!)
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.ptsTo_persist_dfrac tp .full (X86.Obj.leBytes64 tp)))))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _)))) ?_
  -- 0x0c: call __set_thread_area (re-expose `CodeAtomLoaded set_thread_areaAtom pl` at position 2; consumed by call!)
  have hAlign5 : X86.rspAligned16 (rb5.readReg64 .rsp) := by
    rw [hrsp5]; dsimp [X86.rspAligned16, X86.rspAlignedEntry] at halign0 ⊢
    have hsp := (rb0.readReg64 .rsp).isLt; omega
  have hrsp5Ge : 8 ≤ (rb5.readReg64 .rsp).toNat := by
    rw [hrsp5]
    have hsub24 : rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 = rb0.readReg64 .rsp - 24#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hsub24, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rb0.readReg64 .rsp).isLt; omega
  have hstaTgt : pl.codeTargetBase (.sym "__set_thread_area" false) = pl.atomAddr set_thread_areaAtomId := by
    unfold LinkPlacement.codeTargetBase LinkPlacement.targetBase; simp [hstaDef, hsta]
  refine X86.Reaches.mono_pre (by
    rw [← X86.sepConj_assoc (X86.ptsTo tp .discarded _), X86.sepConj_comm _ (CodeAtomLoaded set_thread_areaAtom pl),
      X86.sepConj_assoc (CodeAtomLoaded set_thread_areaAtom pl), ← X86.sepConj_assoc (X86.regsOwn rb5),
      X86.sepConj_comm (X86.regsOwn rb5) (CodeAtomLoaded set_thread_areaAtom pl),
      X86.sepConj_assoc (CodeAtomLoaded set_thread_areaAtom pl)]
    exact X86.Entails.refl _) ?_
  refine step_reloc_call (atom := init_tpAtom) (r := { offset := 0xd, kind := .plt32, target := .sym "__set_thread_area" false, addend := -4 })
    (off := 0xc) (cap := cap - 8 - 8 - 8) (fnSpec := setThreadAreaFnSpec oldFs tp)
    hext (by decide) rfl rfl hnotls rfl (by decide) (by decide) (by dsimp; omega) rfl hAlign5 hrsp5Ge
    (by simpa [rb5, rb4, rb3, rb2, rb1, X86Regs.writeReg64] using hdf0) (by dsimp [setThreadAreaFnSpec]; omega)
    (by rw [hstaTgt]; exact set_thread_area_fnSpecAt oldFs tp)
    (by
      have hp : (setThreadAreaFnSpec oldFs tp).spec.pre (readCallConvArgs sysv6Cc rb5) =
          (⌜rb5.readReg64 .rdi = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat⌝ ∗ X86.fsBaseOwn oldFs) := by
        dsimp only [setThreadAreaFnSpec, sysv6Cc]; rw [readCallConvArgs_sysv6]
      rw [hp, ← hrsp5]; dsimp only [setThreadAreaFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
      rw [X86.emp_sepConj, X86.emp_sepConj]
      exact X86.Entails.trans (X86.pure_sepConj_intro_left (φ := rb5.readReg64 .rdi = tp ∧ tp.toNat < X86_USER_VA_LIMIT.toNat) ⟨hrdi5, htpVa⟩ (X86.Entails.refl _)) (by sep_perm))
    fun rb6 hrsp6 hpres6 => ?_
  dsimp only [setThreadAreaFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hrsp5, X86.emp_sepConj, X86.emp_sepConj]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rb6 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine pure_right_elim fun hrax6Eq => ?_
  have hrax6 : rb6.readReg64 .rax = 0#64 := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hrax6Eq
    injection hrax6Eq with h; injection h
  have hloc6 := hpres6.sysv_gprs lookup_sysv6Cc
  have hrbx6 : rb6.readReg64 .rbx = tp := by
    have := hloc6.1; simpa [readReg64_writeReg64_of_ne] using this.trans (by simp [readReg64_writeReg64_of_ne, hrbx5])
  have hdf6 : rb6.rflags.df = false := hpres6.2.1.trans (by simpa [rb5, rb4, rb3, rb2, rb1, X86Regs.writeReg64] using hdf0)
  -- Delegate `0x11..0x69` to `init_tp_mid` with untouched resources bundled into `Frame`
  let Frame :=
    X86.stackBytes (rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64) .full (rb3.readReg64 .rax) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 8#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.fsBaseOwn tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by
    dsimp only [Frame, TlsSelfPtr]; sep_perm : _ ⊢
      X86.ptsTo (pl.symAddr "__libc") .full (List.replicate 1 0#8) ∗
      X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
      X86.ptsTo (tp + 0x10#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x18#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x20#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0x30#64) .full (List.replicate 4 0#8) ∗
      X86.ptsTo (tp + 0x38#64) .full (List.replicate 4 0#8) ∗
      X86.ptsTo (tp + 0x88#64) .full (List.replicate 8 0#8) ∗
      X86.ptsTo (tp + 0xa8#64) .full (List.replicate 8 0#8) ∗ Frame))) ?_
  refine init_tp_mid hlibcDef hsysDef hrax6 hrbx6 hdf6 fun rb13 hrax13 hrsp13_6 hr12_13 hr13_13 hr14_13 hr15_13 hdf13 => ?_
  dsimp only [Frame]
  -- 0x69: add rsp, 8; 0x6d: pop rbx; 0x6e: pop rbp; 0x6f: ret
  have hAddSp := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x69) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (r := .rsp) (imm := 8#64) (rb := rb13) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hAddSp
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x69) (len := 4) (by decide) (by omega) (by decide))
    hAddSp (by sep_perm) ?_
  let rb14 := (rb13.writeReg64 .rsp (rb13.readReg64 .rsp + 8#64)).setRFlags (computeAdd .Q64 (rb13.readReg64 .rsp) 8#64 false rb13.rflags.df).2
  have hrsp13 : rb13.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 - 8#64 := hrsp13_6.trans (hrsp6.trans hrsp5)
  have hrsp14 : rb14.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 - 8#64 := by
    simp [rb14, readReg64_setRFlags, readReg64_writeReg64_self, hrsp13, BitVec.sub_add_cancel]
  -- Reclaim pushed rax slot into stackBytes
  refine reclaim_slot_ctx (sp := rb0.readReg64 .rsp - 8#64 - 8#64) (v := rb3.readReg64 .rax) (by omega : 8 ≤ cap - 8 - 8) (by omega) (by sep_perm) ?_
  -- 0x6d: pop rbx
  have hPopBx := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x6d) (bs := [0x5b#8])
    (dst := .rbx) (q := .full) (v := rb0.readReg64 .rbx) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hPopBx
  rw [hrsp14, BitVec.sub_add_cancel] at hPopBx
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x6d) (len := 1) (by decide) (by omega) (by decide))
    hPopBx (by sep_perm) ?_
  let rb15 := (rb14.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb15 ∗ _)) ?_
  refine reclaim_slot_ctx (sp := rb0.readReg64 .rsp - 8#64) (v := rb0.readReg64 .rbx) (by omega : 8 ≤ cap - 8) (by omega) (by sep_perm) ?_
  -- 0x6e: pop rbp
  have hPopBp := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x6e) (bs := [0x5d#8])
    (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, bv64_add_ofNat] at hPopBp
  rw [show rb15.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 by simp [rb15, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      BitVec.sub_add_cancel] at hPopBp
  refine step_ctx (codeAtomLoaded_noReloc_sub (atom := init_tpAtom) (pl := pl) (off := 0x6e) (len := 1) (by decide) (by omega) (by decide))
    hPopBp (by sep_perm) ?_
  let rb16 := (rb15.writeReg64 .rsp (rb0.readReg64 .rsp)).writeReg64 .rbp (rb0.readReg64 .rbp)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm : _ ⊢ X86.regsOwn rb16 ∗ _)) ?_
  refine reclaim_slot_ctx (sp := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp) (by omega : 8 ≤ cap) hcap264 (by sep_perm) ?_
  -- 0x6f: ret
  have hrax16 : rb16.readReg64 .rax = 0#64 := by
    simp [rb16, rb15, rb14, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrax13]
  have hdf16 : rb16.rflags.df = rb0.rflags.df := by
    change (computeAdd .Q64 _ _ false rb13.rflags.df).2.df = rb0.rflags.df
    exact hdf13.trans hdf0.symm
  have hcs16 : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → rb16.readReg64 r = rb0.readReg64 r := by
    intro r hr; rcases hr with rfl | rfl | rfl | rfl
    · simpa [rb16, rb15, rb14, readReg64_writeReg64_of_ne, readReg64_setRFlags] using
        hr12_13.trans (hloc6.2.2.1.trans (by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]))
    · simpa [rb16, rb15, rb14, readReg64_writeReg64_of_ne, readReg64_setRFlags] using
        hr13_13.trans (hloc6.2.2.2.1.trans (by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]))
    · simpa [rb16, rb15, rb14, readReg64_writeReg64_of_ne, readReg64_setRFlags] using
        hr14_13.trans (hloc6.2.2.2.2.1.trans (by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]))
    · simpa [rb16, rb15, rb14, readReg64_writeReg64_of_ne, readReg64_setRFlags] using
        hr15_13.trans (hloc6.2.2.2.2.2.trans (by simp [rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]))
  have hRet := step_atom_ret_finish (cfg := cfg) (atom := init_tpAtom) (pl := pl) (off := 0x6f)
    (cap := cap) (retAddr := retAddr) (rb0 := rb0) (rb := rb16)
    (PostRes := X86.fsBaseOwn tp ∗ ErrnoOwn tp) hext (by decide) (by omega) (by decide)
    (by simp [rb16, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) hdf16
    ⟨by simp [rb16, rb15, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
     by simp [rb16, readReg64_writeReg64_self],
     hcs16 .r12 (Or.inl rfl), hcs16 .r13 (Or.inr (Or.inl rfl)),
     hcs16 .r14 (Or.inr (Or.inr (Or.inl rfl))), hcs16 .r15 (Or.inr (Or.inr (Or.inr rfl)))⟩
  rw [hrax16] at hRet
  refine X86.Reaches.mono_pre ?_ hRet
  have herr : X86.ptsToU32 (tp + 0x34#64) .full 0#32 ⊢ ErrnoSlot tp := X86.sepExists_intro _ 0#32
  unfold ErrnoOwn
  refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm : _ ⊢
    X86.regsOwn rb16 ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
    X86.fsBaseOwn tp ∗ TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32)) ?_
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ herr)))))

/-! ## 3b. Compact Step Helpers for `__copy_tls`, `__init_tls`, & `__init_libc` -/

public theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

public theorem bv32_and_mask32 (x : BitVec 32) : x.zeroExtend 64 &&& 0xffffffff#64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  exact Nat.mod_eq_of_lt x.isLt

set_option maxRecDepth 2000 in public theorem copy_tlsAtom_len : copy_tlsAtom.bytes.length = 128 := rfl
set_option maxRecDepth 2000 in public theorem init_tlsAtom_len : init_tlsAtom.bytes.length = 379 := rfl
set_option maxRecDepth 2000 in public theorem init_libcAtom_len : init_libcAtom.bytes.length = 377 := rfl
public theorem copy_tlsAtom_notls : ∀ r' ∈ copy_tlsAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
public theorem init_tlsAtom_notls : ∀ r' ∈ init_tlsAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
public theorem init_tlsAtom_simple :
    ∀ r' ∈ init_tlsAtom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
public theorem init_libcAtom_notls : ∀ r' ∈ init_libcAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide
public theorem init_libcAtom_simple :
    ∀ r' ∈ init_libcAtom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem bv64_and_neg8_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) :
    0xfffffffffffffff8#64 &&& x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h3 : i < 3
  · have hlow : x.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      have hd : x.toNat / 2 ^ i % 2 = 0 := by match i, h3 with | 0, _ | 1, _ | 2, _ => omega
      simp [hd]
    rw [hlow, Bool.and_false]
  · have hm : ∀ k < 64, 3 ≤ k → (0xfffffffffffffff8#64).getLsbD k = true := by decide
    rw [hm i hi (by omega), Bool.true_and]

public theorem bv64_copy_tls_align {mem : BitVec 64} (hmod8 : mem.toNat % 8 = 0) :
    (0#64 - 8#64) &&& (0xe0#64 + mem + 0xffffffffffffff38#64) = mem + 0x18#64 := by
  have h1 : (0#64 : BitVec 64) - 8#64 = 0xfffffffffffffff8#64 := by decide
  have h2 : (0xe0#64 : BitVec 64) + 0xffffffffffffff38#64 = 0x18#64 := by decide
  rw [h1, BitVec.add_comm 0xe0#64 mem, BitVec.add_assoc, h2]
  exact bv64_and_neg8_of_mod8 (by
    rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 by rfl,
      Nat.mod_mod_of_dvd _ ⟨2 ^ 61, by decide⟩]; omega)

public theorem step_atom_push {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {spNew v : BitVec 64}
    {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length))
    (hrsp : rb.readReg64 .rsp - 8#64 = spNew) (hval : rb.readReg64 src = v)
    (hperm : PreRest ⊢ X86.ptsToUninit spNew 8 ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn (rb.writeReg64 .rsp spNew) ∗
        X86.ptsToU64 spNew .full v ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  have hst := X86.step_push_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  rw [bv64_add_ofNat, hrsp, hval] at hst
  exact step_ctx (codeAtomLoaded_noReloc_sub hno hbnd heq) hst
    (X86.Entails.trans (X86.sepConj_mono_right _ hperm) (by sep_perm))
    (X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm)) hk)

public theorem step_atom_pop {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {spOld spNew v : BitVec 64}
    {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length))
    (hrsp : rb.readReg64 .rsp = spOld) (hrspN : spOld + 8#64 = spNew)
    (hperm : PreRest ⊢ X86.ptsToU64 spOld .full v ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (CodeAtomLoaded atom pl ∗ X86.regsOwn ((rb.writeReg64 .rsp spNew).writeReg64 dst v) ∗
        X86.ptsToU64 spOld .full v ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  have hst := X86.step_pop_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (q := .full) (v := v) (rb := rb) (hext _) hpos hle15 hdec
  dsimp only at hst; rw [bv64_add_ofNat, hrsp, hrspN] at hst
  exact step_ctx (codeAtomLoaded_noReloc_sub hno hbnd heq) hst
    (X86.Entails.trans (X86.sepConj_mono_right _ hperm) (by sep_perm))
    (X86.Reaches.mono_pre (X86.sepConj_mono_right _ (by sep_perm)) hk)

public theorem step_atom_reg {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off nextOff : Nat} {bs : List (BitVec 8)} {rb rb' : X86Regs}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hst : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 nextOff⌝ ∗ X86.regsOwn rb'))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 nextOff)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ F) post :=
  step_ctx (codeAtomLoaded_noReloc_sub hno hbnd heq) hst (X86.Entails.refl _) hk

public theorem step_atom_reg_af {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {bs : List (BitVec 8)} {rb rb' : X86Regs} {uf : RFlagsMask}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hno : sliceHasNoReloc atom.relocs off bs.length = true) (hbnd : off + bs.length ≤ atom.bytes.length)
    (heq : (atom.bytes.drop off).take bs.length = bs)
    (hst : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length)⌝ ∗
        ∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbF⌝ ∗ X86.regsOwn rbF))
    (hk : ∀ rbF : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbF →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (CodeAtomLoaded atom pl ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ F) post :=
  step_ctx_exists (codeAtomLoaded_noReloc_sub hno hbnd heq) hst (X86.Entails.refl _) hk

public theorem step_reloc_sub64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    {off vaOff : Nat} {pre : List (BitVec 8)} {dst : Reg64} {q : Dfrac} {val : BitVec 64}
    {rb : X86Regs} {PreRest F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .pc32)
    (hnotls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hoffPre : off + pre.length = r.offset)
    (hnoPre : sliceHasNoReloc atom.relocs off pre.length = true)
    (heqPre : (atom.bytes.drop off).take pre.length = pre)
    (hbnd : r.offset + 4 ≤ atom.bytes.length) (hlen15 : pre.length + 4 ≤ 15)
    (hadd : 4#64 + BitVec.ofInt 64 r.addend = BitVec.ofNat 64 vaOff)
    (hdec : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode (pre ++ [b0, b1, b2, b3]) =
        some (.alu .sub .Q64 (.reg dst) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }),
          pre.length + 4))
    (hperm : PreRest ⊢ X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
      (CodeAtomLoaded atom pl ∗
        X86.regsOwn ((rb.writeReg64 dst (rb.readReg64 dst - val)).setRFlags (computeSub .Q64 (rb.readReg64 dst) val false rb.rflags.df).2) ∗
        X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ X86.regsOwn rb ∗ PreRest) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hperm)) ?_
  have hcode := codeAtomLoaded_reloc_insn (pl := pl) (suf := []) hmem (Or.inl hkind) hnotls hoffPre hnoPre heqPre
    (fun h => absurd rfl h) (by simp) (by simpa using hbnd) (by simpa using hlen15)
  simp only [List.append_nil, hkind] at hcode
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ hcode))
      (by sep_perm : _ ⊢
        ⌜X86.Obj.relocInRange .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true⌝ ∗
        (CodeAtomLoaded atom pl ∗
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend) ∗
          X86.regsOwn rb ∗ X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F)))) ?_
  refine X86.reaches_pure_elim fun hin => ?_
  let pcR := pl.atomAddr atom.id + BitVec.ofNat 64 r.offset
  let rbs := patchCodeRelocBytes .pc32 pcR (pl.codeTargetBase r.target) r.addend
  rcases hrbs : rbs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
    first | (have hl : rbs.length = 4 := rfl; simp only [hrbs, List.length_nil, List.length_cons] at hl; omega) | skip
  have hlen : (pre ++ [b0, b1, b2, b3]).length = pre.length + 4 := by simp
  have hva : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
    have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (pre.length + 4) = pcR + 4#64 := by
      dsimp [pcR]; rw [bv64_add_ofNat, ← hoffPre, show off + (pre.length + 4) = off + pre.length + 4 by omega, ← bv64_add_ofNat]
    rw [hpc, ← hrbs]; exact pc32_target_eq hin hadd
  rw [show patchCodeRelocBytes .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = [b0, b1, b2, b3] from hrbs]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (pre ++ [b0, b1, b2, b3]) ∗ X86.regsOwn rb ∗
    X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ _) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))
    (hext _) (X86.Entails.refl _) (by omega) (by omega) (by rw [hlen]; exact hdec b0 b1 b2 b3)
    (rb' := (rb.writeReg64 dst (rb.readReg64 dst - val)).setRFlags (computeSub .Q64 (rb.readReg64 dst) val false rb.rflags.df).2)
    (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      subst hrb
      have ha : X86.evalAddr s { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }
          (pre ++ [b0, b1, b2, b3]).length = pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff := by
        simp only [X86.evalAddr, X86.evalEffectiveOffset, ↓reduceIte, hrip, hlen]; exact hva
      have hrl : (AsmCore.leBytes64 val).length = 8 := AtomSep.Pure.leBytes64_length val
      rw [hrl] at hcr
      have hresEq : (computeSub .Q64 (s.readReg64 dst) val false s.rflags.df).1 = s.readReg64 dst - val := by
        unfold computeSub opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64, BitVec.sub_zero]
      have hres : X86.execInstPure (.alu .sub .Q64 (.reg dst) (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }))
            (pre ++ [b0, b1, b2, b3]).length s =
          EvalResult.pure (((s.writeReg64 dst (s.readReg64 dst - val)).setRFlags
            (computeSub .Q64 (s.readReg64 dst) val false s.rflags.df).2).setRip
              (pl.atomAddr atom.id + BitVec.ofNat 64 (off + pre.length + 4))) := by
        dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, readOpSize, writeRmOperand,
          CpuState.readRegSize, CpuState.writeRegSize, opSizeMask, OpSize.bytes]
        rw [ha, hcr]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, read64_of_leBytes64_tls hbytes,
          hrip, hlen, bv64_add_ofNat,
          show off + (pre.length + 4) = off + pre.length + 4 by omega, hresEq]
        rfl
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => by
      rw [X86Regs.agreeExcept_zero_iff.mp hag]
      exact X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
        (CodeAtomLoaded atom pl ∗ X86.regsOwn _ ∗
          X86.ptsToU64 (pl.codeTargetBase r.target + BitVec.ofNat 64 vaOff) q val ∗ F) ∗ _)
        (X86.sepConj_elim_left _ _)) hk)

/-- Pure 64-bit `add r64, r64` (deterministic). -/
public theorem step_add64_rr {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst + rb.readReg64 src
    let rf := (computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine X86.Reaches.step_pure_det (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 dst res).setRFlags rf) hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq; simp [res, BitVec.toNat_add]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 dst (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags
    (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    ((X86Regs.ofState s).writeReg64 dst res).setRFlags rf
  rw [hres]; rfl

/-- Pure 64-bit `and r64, r64` (`af` undef). -/
public theorem step_and64_rr {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst &&& rb.readReg64 src
    let rf := (computeLogicFlags .Q64 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 dst res).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res rf
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := (rb.writeReg64 dst res).setRFlags rf) (ug := 0#16) (uf := { af := true })
    hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure `test r64, r64` step. -/
public theorem step_test64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro rf
  refine X86.Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
    (rb' := rb.setRFlags rf) (ug := 0#16) (uf := { af := true })
    hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize, opSizeMask]
  rw [BitVec.and_self, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end VerifiedLibraries.MuslX86
