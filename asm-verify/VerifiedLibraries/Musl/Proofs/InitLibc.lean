/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.StaticInitTls
public import VerifiedLibraries.Musl.Proofs.Memset
public import VerifiedLibraries.Musl.Proofs.InitDummy
public import VerifiedLibraries.Musl.Proofs.TsdDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.InitLibcV4
import VerifiedLibraries.Musl.Proofs.V5Helpers

/-!
# Musl `__init_libc` Proof (`VerifiedLibraries.Musl.Proofs.InitLibc`)

Verifies `init_libcAtom` (`__init_libc(char **envp, char *pn)`, 432 bytes / 108 instructions) as a
single whole-atom `NoTpidr` function (`Generated.InitLibcV4`) on **ProofLib V5 Tier 0 (`MidProg`)**:
1. Direct `SepProp` framing holds the mutable musl globals (`__environ`, `__libc`, `__hwcap`,
   `__sysinfo`, `__progname_full`, `__progname`), immutable `.discarded` `execve` slices
   (`execveTableWords` at `sp0` and `argv[0]` C-string at `execveArgvStrBase inputs`), and the
   stack-allocated `aux[38]` table (`ab 0 + 48`, 304 bytes) split via `prog_alloca_split`.
2. External calls (`bl memset`, `bl __init_tls`, `bl __init_ssp`) step directly via `prog_ext_call!`
   against `Arm64EnvCtx.withCall` and `Arm64ExtSound`.
3. Three `wpBlockTerm_loop_gen` loops discharge the `envp` scan, `auxv` population
   (`Pure.scanAuxvPairs`), and `argv[0]` basename `'/'` scan; the non-SUID exit reclaims `aux[38]`
   into `midAllocaRes` via `prog_reclaim` and returns.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.InitLibcV4

private abbrev Bytes := List (BitVec 8)

/-! ## 1. Context, Placement, & Contract (`initLibcCtx`, `MuslInitLibcPlacement`, `initLibcSpec`) -/

public section

/-- Persistent code-atom and GOT context required by `init_libcAtom` and its callees
    (`memset`, `__init_tls` → `__copy_tls` + `__init_tp` → `__set_thread_area`, `__init_ssp`). -/
@[expose] def initLibcCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗ CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true)

instance instSepPersistentInitLibcCtx (pl : LinkPlacement) :
    SepPersistent (initLibcCtx pl) := by unfold initLibcCtx; infer_instance

/-- Pure symbol-resolution, veneer-absence, and `.bss` address-bound side conditions for
    `__init_libc` and its callees on `pl : LinkPlacement`. Every field defaults to `by decide` so
    concrete linked ELF placements instantiate `{}` automatically. -/
structure MuslInitLibcPlacement (pl : LinkPlacement) : Prop where
  init_libc_sym : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtom.id := by decide
  memset_sym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  ven_memset : pl.veneerAt init_libcAtom.id 0x28 = none := by decide
  init_tls_sym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id := by decide
  ven_init_tls : pl.veneerAt init_libcAtom.id 0xe0 = none := by decide
  copy_tls_sym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id := by decide
  ven_copy_tls : pl.veneerAt init_tlsAtom.id 0x17c = none := by decide
  init_tp_sym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id := by decide
  ven_init_tp : pl.veneerAt init_tlsAtom.id 0x180 = none := by decide
  set_tp_sym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id := by decide
  ven_set_tp : pl.veneerAt init_tpAtom.id 0x14 = none := by decide
  init_ssp_sym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id := by decide
  ndef_init_ssp : pl.undefWeak "__init_ssp" = false := by decide
  ven_init_ssp : pl.veneerAt init_libcAtom.id 0xe8 = none := by decide
  environ_sym : pl.symAddr "__environ" = pl.atomAddr environAtom.id := by decide
  libc_sym : pl.symAddr "__libc" = pl.atomAddr libcAtom.id := by decide
  hwcap_sym : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtom.id := by decide
  sysinfo_sym : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtom.id := by decide
  progname_full_sym : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtom.id := by decide
  progname_sym : pl.symAddr "__progname" = pl.atomAddr prognameAtom.id := by decide
  default_stacksize_sym :
    pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtom.id := by decide
  libc_bound : (pl.atomAddr libcAtom.id).toNat + libcAtom.size ≤ 2 ^ 64 := by decide
  builtin_tls_bound :
    (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 := by decide

/-- Initial writable `.data` and zero-initialized `.bss` globals consumed by `__init_libc`. -/
@[expose] def initLibcGlobalsInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗ BssDataAtomInit environAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗ BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit progname_fullAtom pl ∗ BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit libcAtom pl ∗ BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl

/-- Initialized global-variable ownership produced by `__init_libc` (retaining full ownership of
    all non-TLS globals so callers can inspect, frame, or discard them). -/
@[expose] def initLibcGlobalsPost (pl : LinkPlacement) : SepProp :=
  (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
  (∃ₛ environOut, ⌜environOut.length = environAtom.size⌝ ∗
    ptsTo (pl.symAddr "__environ") .full environOut) ∗
  (∃ₛ hwcapOut, ⌜hwcapOut.length = hwcapAtom.size⌝ ∗
    ptsTo (pl.symAddr "__hwcap") .full hwcapOut) ∗
  (∃ₛ sysinfoOut, ⌜sysinfoOut.length = sysinfoAtom.size⌝ ∗
    ptsTo (pl.symAddr "__sysinfo") .full sysinfoOut) ∗
  (∃ₛ progFullOut, ⌜progFullOut.length = progname_fullAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname_full") .full progFullOut) ∗
  (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname") .full progOut) ∗
  (∃ₛ libcOut, ⌜libcOut.length = libcAtom.size⌝ ∗
    ptsTo (pl.symAddr "__libc") .full libcOut)

/-- AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed = 480 = 400 + 80`) on a static binary
    with no `PT_TLS` program header (`∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32`). -/
@[expose] def initLibcSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
      phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsInit pl ∗ tpidrOwn .full oldTp
  post := fun _ _ =>
    ErrnoOwn ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl

#derive_abi_frames initLibcSpec

/-- TSD-aware AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed = 480 = 400 + 80`) on a
    static binary with no `PT_TLS` program header, retaining `ThreadTlsFullOwn 0#64 0#8 0#64`. -/
@[expose] def initLibcTsdSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 480
  pre := (initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp).pre
  post := fun _ _ =>
    ThreadTlsFullOwn 0#64 0#8 0#64 ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl

#derive_abi_frames initLibcTsdSpec

end

/-! ## 2. Pure Byte-Slice, Execve-Table, Auxiliary-Table, & BitVec Helpers -/

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 : ((0xfffffffffffff000#64 : BitVec 64).getLsbD i &&
        (0xfff#64 : BitVec 64).getLsbD i) = false := by revert i hi; decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a.getLsbD i with
    | false => rfl
    | true => simpa using h0
  have hor : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0xfff#64) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ((0xfffffffffffff000#64 : BitVec 64).getLsbD i ||
        (0xfff#64 : BitVec 64).getLsbD i) = true := by revert i hi; decide
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    cases a.getLsbD i with
    | false => rfl
    | true => simpa using h1
  rw [BitVec.add_eq_or_of_and_eq_zero (x := a &&& 0xfffffffffffff000#64) (y := a &&& 0xfff#64) hdisj]
  exact hor

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64} (htag : tag.toNat < Pure.auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have hlt : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show tag.toNat <<< 3 = 8 * tag.toNat by omega, Nat.mod_eq_of_lt (by omega)]

private theorem replicate_zero_flatMap_leBytes64 (n : Nat) :
    (List.replicate n 0#64).flatMap leBytes64 = List.replicate (8 * n) 0#8 := by
  have hz : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, hz, ih]; rfl

private theorem initAuxTable_flatMap_leBytes64 :
    Pure.initAuxTable.flatMap leBytes64 = List.replicate 304 0#8 :=
  replicate_zero_flatMap_leBytes64 Pure.auxCnt

private theorem flatMap_leBytes64_length (tbl : List (BitVec 64)) :
    (tbl.flatMap leBytes64).length = 8 * tbl.length := by
  induction tbl with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, AtomSep.Pure.leBytes64_length, ih,
      List.length_cons]; omega

private theorem drop_eight_add_leBytes64 (w : BitVec 64) (n : Nat) (rest : List (BitVec 8)) :
    List.drop (8 * (n + 1)) (leBytes64 w ++ rest) = List.drop (8 * n) rest := by
  have hw : (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length w
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hw]; omega), List.nil_append,
    show 8 * (n + 1) - (leBytes64 w).length = 8 * n by rw [hw]; omega]

private theorem readSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (hk : k < tbl.length),
      AtomSep.Pure.readSlice (tbl.flatMap leBytes64) (8 * k) 8 = leBytes64 (tbl[k]'hk)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by
    unfold AtomSep.Pure.readSlice
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    exact List.take_left' (AtomSep.Pure.leBytes64_length w)
  | w :: ws, k + 1, hk => by
    unfold AtomSep.Pure.readSlice; rw [List.flatMap_cons, drop_eight_add_leBytes64]
    exact readSlice_flatMap_leBytes64 ws k (Nat.lt_of_succ_lt_succ hk)

private theorem writeSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (val : BitVec 64), k < tbl.length →
      AtomSep.Pure.writeSlice (tbl.flatMap leBytes64) (8 * k) (leBytes64 val) =
        (tbl.set k val).flatMap leBytes64
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, 0, val, _ => by
    simp only [Nat.mul_zero, List.flatMap_cons, List.set_cons_zero]
    exact AtomSep.writeSlice_append_left_exact (by simp [AtomSep.Pure.leBytes64_length])
  | w :: ws, k + 1, val, hk => by
    simp only [List.flatMap_cons, List.set_cons_succ]
    rw [AtomSep.writeSlice_append_right_of_le (AtomSep.Pure.leBytes64_length w) (by omega),
      show 8 * (k + 1) - 8 = 8 * k by omega,
      writeSlice_flatMap_leBytes64 ws k val (Nat.lt_of_succ_lt_succ hk)]

private theorem take_append_drop_eq_writeSlice (bs newBs : List (BitVec 8)) (off : Nat)
    (hlen : newBs.length = 8) :
    bs.take off ++ newBs ++ bs.drop (off + 8) = AtomSep.Pure.writeSlice bs off newBs := by
  simp [AtomSep.Pure.writeSlice, hlen, List.append_assoc]

private theorem word64OfBytesLE_flatMap_leBytes64 (tbl : List (BitVec 64)) (k : Nat)
    (hk : k < tbl.length) : word64OfBytesLE (tbl.flatMap leBytes64) (8 * k) = tbl[k]'hk := by
  have hbnd : 8 * k + 8 ≤ (tbl.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length]; omega
  have hle : leBytes64 (word64OfBytesLE (tbl.flatMap leBytes64) (8 * k)) =
      leBytes64 (tbl[k]'hk) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd]; exact readSlice_flatMap_leBytes64 tbl k hk
  simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle

private theorem flatMap_bytesLE8_eq_leBytes64 (ws : List (BitVec 64)) :
    ws.flatMap (Obj.bytesLE 8) = ws.flatMap leBytes64 :=
  congrArg (fun f => ws.flatMap f) (funext fun w => (AtomSep.Pure.leBytes64_eq_bytesLE w).symm)

private theorem pure_scanAuxvPairs_eq_foldl (pairs : List (BitVec 64 × BitVec 64))
    (tbl : List (BitVec 64)) (tag : BitVec 64)
    (htbl : tbl.length = Pure.auxCnt) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs tbl)[tag.toNat]'(by simp [htbl, htag]) =
      pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) (tbl[tag.toNat]'(by omega)) := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    simp only [Pure.scanAuxvPairs_cons, List.foldl_cons]
    rw [ih (Pure.updateAuxSlot tbl p.1 p.2) (by simp [htbl])]; congr 1
    by_cases heq : p.1 == tag
    · have hp : p.1 = tag := beq_iff_eq.mp heq; subst hp
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_same htbl htag
    · simp only [Bool.not_eq_true] at heq
      have hne_nat : tag.toNat ≠ p.1.toNat :=
        fun h => (beq_eq_false_iff_ne.mp heq) (BitVec.eq_of_toNat_eq h.symm)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_ne htbl htag hne_nat

private theorem pure_scanAuxvPairs_init_eq_process (pairs : List (BitVec 64 × BitVec 64))
    (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs Pure.initAuxTable)[tag.toNat]'(by simp [htag]) =
      AtomSep.Process.scanAuxvPairs pairs tag := by
  rw [pure_scanAuxvPairs_eq_foldl pairs Pure.initAuxTable tag Pure.initAuxTable_length htag]
  have hz : Pure.initAuxTable[tag.toNat]'(by simp [htag]) = 0#64 := by simp [Pure.initAuxTable]
  rw [hz]; rfl

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := Pure.scanAuxvPairs pairs Pure.initAuxTable
    tbl.length = Pure.auxCnt ∧ tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧ tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  rcases hscan with ⟨_, h3, h4, h5, h6, _, _, _, h11, h12, h13, h14, _, _, _, h23, _, _, _, _,
    huid_eq, hgid_eq, _⟩
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem val_encodeLE_w64 (w : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := by
  change (List.range 8).map (fun i => (w >>> (8 * i)).truncate 8) = leBytes64 w
  simp only [leBytes64, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.mul_zero, BitVec.ushiftRight_zero]
  rfl

private theorem val_decodeLE_w64_leBytes64 (w : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 w) = .int .w64 w := by
  rw [← val_encodeLE_w64]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem trunc32_zext64_zext8_ne_zero {b : BitVec 8} (hb : b ≠ 0#8) :
    ((b.zeroExtend 64).truncate 32 != 0#32) = true := by
  apply bne_iff_ne.mpr; intro hz; apply hb; apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat hz
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat ⊢
  have hlt : b.toNat < 256 := b.isLt; omega

private theorem getElem_flatMap_pair_even :
    ∀ (ps : List (BitVec 64 × BitVec 64)) (k : Nat) (hk : k < ps.length),
      (ps.flatMap fun (t, v) => [t, v])[2 * k]'(by rw [ElfInitCore.length_flatMap_pair_words]; omega) =
        (ps[k]'hk).1
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ps, k + 1, hk => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_even ps k (Nat.lt_of_succ_lt_succ hk)

private theorem getElem_flatMap_pair_odd :
    ∀ (ps : List (BitVec 64 × BitVec 64)) (k : Nat) (hk : k < ps.length),
      (ps.flatMap fun (t, v) => [t, v])[2 * k + 1]'(by rw [ElfInitCore.length_flatMap_pair_words]; omega) =
        (ps[k]'hk).2
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ps, k + 1, hk => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_odd ps k (Nat.lt_of_succ_lt_succ hk)

private theorem getElem_append_mid {α : Type _} {pre mid suf : List α} {idx k : Nat}
    (hidx : idx = pre.length + k) (hk : k < mid.length) :
    ∃ (h : idx < (pre ++ mid ++ suf).length), (pre ++ mid ++ suf)[idx]'h = mid[k]'hk := by
  have h : idx < (pre ++ mid ++ suf).length := by simp only [List.length_append]; omega
  refine ⟨h, ?_⟩
  subst hidx
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem execveTableWords_unpadded (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    ∃ pad : List (BitVec 64),
      execveTableWords inputs phdrAddr 56 phnum entryAddr =
        ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
        (execveEnvpAddrs inputs ++ [0#64]) ++
        ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++ [(AuxvTag.null, 0#64)]).flatMap
          fun (t, v) => [t, v]) ++ pad := by
  dsimp only [execveTableWords, ElfInitCore.execveTableWordsFor]
  exact ⟨[], by
    simp only [execveArgvAddrs, execveEnvpAddrs, execveAuxvEntries, execveFixedAuxvEntries,
      ElfInitCore.execveAuxvEntriesFor, ElfInitCore.execveFixedAuxvEntriesFor,
      List.append_assoc, List.append_nil]⟩

private theorem execveTableWords_envp_getElem (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {j : Nat} (hj : j < inputs.envp.length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    ∃ (hidx : inputs.argv.length + 2 + j < ws.length),
      ws[inputs.argv.length + 2 + j]'hidx = (execveEnvpAddrs inputs)[j]'(by simp [hj]) := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  have h1 : ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]).length =
      inputs.argv.length + 2 := by simp
  have hmid := getElem_append_mid
    (pre := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64])
    (mid := execveEnvpAddrs inputs)
    (suf := [0#64] ++ ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad)
    (idx := inputs.argv.length + 2 + j) (k := j) (by omega) (by simp [hj])
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr =
      ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
      execveEnvpAddrs inputs ++
      ([0#64] ++ ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
        [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad) := by
    rw [hws]; simp [List.append_assoc]
  simpa [hws'] using hmid

private theorem execveTableWords_envp_null (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    ∃ (hidx : inputs.argv.length + 2 + inputs.envp.length < ws.length),
      ws[inputs.argv.length + 2 + inputs.envp.length]'hidx = 0#64 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  have h1 : ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
      execveEnvpAddrs inputs).length = inputs.argv.length + 2 + inputs.envp.length := by simp; omega
  have hmid := getElem_append_mid
    (pre := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
      execveEnvpAddrs inputs)
    (mid := [0#64])
    (suf := ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad)
    (idx := inputs.argv.length + 2 + inputs.envp.length) (k := 0) (by omega) (by simp)
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr =
      ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
        execveEnvpAddrs inputs) ++ [0#64] ++
      (((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
        [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad) := by
    rw [hws]; simp [List.append_assoc]
  simpa [hws'] using hmid

private theorem execveTableWords_auxv_tag (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k
    ∃ (hidx : idx < ws.length),
      ws[idx]'hidx = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).1 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
    [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * k < aux.length := by
    have hl : aux.length = 2 * ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k) (k := 2 * k) (by omega) haux
  have hget : aux[2 * k]'haux = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).1 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_even _ k (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hk]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

private theorem execveTableWords_auxv_val (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k + 1
    ∃ (hidx : idx < ws.length),
      ws[idx]'hidx = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).2 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
    [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * k + 1 < aux.length := by
    have hl : aux.length = 2 * ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k + 1) (k := 2 * k + 1) (by omega) haux
  have hget : aux[2 * k + 1]'haux = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).2 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_odd _ k (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hk]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

private theorem execveTableWords_auxv_null (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * pairs.length
    ∃ (hidx : idx < ws.length), ws[idx]'hidx = 0#64 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (pairs ++ [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * pairs.length < aux.length := by
    have hl : aux.length = 2 * (pairs.length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * pairs.length)
    (k := 2 * pairs.length) (by omega) haux
  have hget : aux[2 * pairs.length]'haux = 0#64 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_even _ pairs.length (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp [AuxvTag.null]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

/-! ## 3. Run Parameters, Direct `SepProp` Memory Steppers, & External Callees -/

/-- Static parameters for a single invocation of `__init_libc`. -/
private structure InitLibcRun where
  pl : LinkPlacement
  sp0 : BitVec 64
  inputs : ProcessInputs
  phdrAddr : BitVec 64
  phnum : Nat
  entryAddr : BitVec 64
  phdrBytes : List (BitVec 8)
  oldTp : BitVec 64
  s0 : List (BitVec 8)
  ab0 : BitVec 64
  stackSzBs : List (BitVec 8)

private abbrev InitLibcRun.auxBase (r : InitLibcRun) : BitVec 64 := r.ab0 + 48#64
private abbrev InitLibcRun.argv0Ptr (r : InitLibcRun) : BitVec 64 := execveArgvStrBase r.inputs
private abbrev InitLibcRun.envpPtr (r : InitLibcRun) : BitVec 64 := execveEnvpPtr r.sp0 r.inputs
private abbrev InitLibcRun.auxvPtr (r : InitLibcRun) : BitVec 64 := execveAuxvPtr r.sp0 r.inputs
private abbrev InitLibcRun.tableWords (r : InitLibcRun) : List (BitVec 64) :=
  execveTableWords r.inputs r.phdrAddr 56 r.phnum r.entryAddr
private abbrev InitLibcRun.tableBytes (r : InitLibcRun) : Bytes :=
  r.tableWords.flatMap (Obj.bytesLE 8)
private abbrev InitLibcRun.pairs (r : InitLibcRun) : List (BitVec 64 × BitVec 64) :=
  execveAuxvEntries r.inputs r.phdrAddr 56 r.phnum r.entryAddr
private abbrev InitLibcRun.tblFinal (r : InitLibcRun) : List (BitVec 64) :=
  Pure.scanAuxvPairs r.pairs Pure.initAuxTable
private abbrev InitLibcRun.sysinfoVal (r : InitLibcRun) : BitVec 64 :=
  r.tblFinal[32]'(by simp [InitLibcRun.tblFinal]; decide)
private abbrev InitLibcRun.hwcapVal (r : InitLibcRun) : BitVec 64 :=
  r.tblFinal[16]'(by simp [InitLibcRun.tblFinal]; decide)

/-- Pure validity and non-wrap bounds for `InitLibcRun`. -/
private structure InitLibcRunOk (r : InitLibcRun) : Prop where
  hv : r.inputs.Valid
  hsp0 : r.sp0 = execveInitialSp r.inputs
  hphnum_lt : r.phnum < 2 ^ 64
  hphdr_len : r.phdrBytes.length = 56 * r.phnum
  hphdr_bound : r.phdrAddr.toNat + 56 * r.phnum ≤ 2 ^ 64
  hno_tls : ∀ i < r.phnum, word32OfBytesLE r.phdrBytes (56 * i) ≠ 7#32
  hs0_nn : 0#8 ∉ r.s0
  hargv0_nz : r.argv0Ptr ≠ 0#64
  hstack_len : r.stackSzBs.length = default_stacksizeAtom.size
  hbuiltin_bound : (r.pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64
  nw_table : r.sp0.toNat + r.tableBytes.length ≤ 2 ^ 64
  nw_argv0 : r.argv0Ptr.toNat + (r.s0 ++ [0#8]).length ≤ 2 ^ 64
  nw_ab0 : r.ab0.toNat + 352 ≤ 2 ^ 64

private theorem InitLibcRunOk.nw_aux {r : InitLibcRun} (hok : InitLibcRunOk r) :
    r.auxBase.toNat + 304 ≤ 2 ^ 64 := by
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  have hlt : r.ab0.toNat + 48 < 2 ^ 64 := by have := hok.nw_ab0; omega
  have hadd : r.auxBase.toNat = r.ab0.toNat + 48 := by
    dsimp only [InitLibcRun.auxBase]; rw [BitVec.toNat_add, h48, Nat.mod_eq_of_lt hlt]
  have := hok.nw_ab0; omega

section MidMemSteppers

variable {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Step a 64-bit `Op.load` from `ptsTo r.auxBase .full (tbl.flatMap leBytes64)` at slot `idx`. -/
private theorem wpMidOps_load_aux {r : InitLibcRun} {addrVar : VarId}
    {tbl : List (BitVec 64)} {idx : Nat} {F : SepProp}
    (htbl : tbl.length = Pure.auxCnt) (hidx : idx < Pure.auxCnt)
    (hAddr : (envGet env addrVar).as64 = r.auxBase + BitVec.ofNat 64 (8 * idx))
    (hCont : (ptsTo r.auxBase .full (tbl.flatMap leBytes64) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest
        (.int .w64 (tbl[idx]'(by rw [htbl]; exact hidx)) :: env) k) :
    (ptsTo r.auxBase .full (tbl.flatMap leBytes64) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have hBound : 8 * idx + MemW.w64.bytes ≤ (tbl.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length, htbl]; have : Pure.auxCnt = 38 := rfl; change 8 * idx + 8 ≤ _; omega
  refine wpOps_load_slice_erased (A := midArch arm64V4Arch Φ) (w := .w64) (off := 8 * idx)
    hAddr hBound ?_
  have hSlice : ((tbl.flatMap leBytes64).drop (8 * idx)).take MemW.w64.bytes =
      leBytes64 (tbl[idx]'(by rw [htbl]; exact hidx)) :=
    readSlice_flatMap_leBytes64 tbl idx (by rw [htbl]; exact hidx)
  rw [hSlice, val_decodeLE_w64_leBytes64]
  exact hCont

/-- Step a 64-bit `Op.store` into `ptsTo r.auxBase .full (tbl.flatMap leBytes64)` at slot `idx`. -/
private theorem wpMidOps_store_aux {r : InitLibcRun} {addrVar valVar : VarId}
    {tbl : List (BitVec 64)} {idx : Nat} {val : BitVec 64} {F : SepProp}
    (htbl : tbl.length = Pure.auxCnt) (hidx : idx < Pure.auxCnt)
    (hAddr : (envGet env addrVar).as64 = r.auxBase + BitVec.ofNat 64 (8 * idx))
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (ptsTo r.auxBase .full ((tbl.set idx val).flatMap leBytes64) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    (ptsTo r.auxBase .full (tbl.flatMap leBytes64) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  have hBound : 8 * idx + MemW.w64.bytes ≤ (tbl.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length, htbl]; have : Pure.auxCnt = 38 := rfl; change 8 * idx + 8 ≤ _; omega
  refine wpOps_store_slice_erased (A := midArch arm64V4Arch Φ) (w := .w64)
    (off := 8 * idx) (endOff := 8 * idx + 8) (newBs := leBytes64 val)
    hAddr (by rw [hVal, val_encodeLE_w64]) (AtomSep.Pure.leBytes64_length val) hBound rfl ?_
  rw [take_append_drop_eq_writeSlice _ _ _ (AtomSep.Pure.leBytes64_length val),
    writeSlice_flatMap_leBytes64 tbl idx val (by rw [htbl]; exact hidx)]
  exact hCont

/-- Step a 64-bit `Op.load` from `ptsTo r.sp0 .discarded r.tableBytes` at word `idx`. -/
private theorem wpMidOps_load_table {r : InitLibcRun} {addrVar : VarId}
    {idx : Nat} {F : SepProp}
    (hidx : idx < r.tableWords.length)
    (hAddr : (envGet env addrVar).as64 = r.sp0 + BitVec.ofNat 64 (8 * idx))
    (hCont : (ptsTo r.sp0 .discarded r.tableBytes ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest
        (.int .w64 (r.tableWords[idx]'hidx) :: env) k) :
    (ptsTo r.sp0 .discarded r.tableBytes ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have hlen : r.tableBytes.length = 8 * r.tableWords.length :=
    ElfInitCore.length_flatMap_bytesLE8 r.tableWords
  have hBound : 8 * idx + MemW.w64.bytes ≤ r.tableBytes.length := by
    change 8 * idx + 8 ≤ _; omega
  refine wpOps_load_slice_erased (A := midArch arm64V4Arch Φ) (w := .w64) (off := 8 * idx)
    hAddr hBound ?_
  have hSlice : (r.tableBytes.drop (8 * idx)).take MemW.w64.bytes =
      leBytes64 (r.tableWords[idx]'hidx) := by
    change AtomSep.Pure.readSlice (r.tableWords.flatMap (Obj.bytesLE 8)) (8 * idx) 8 = _
    rw [flatMap_bytesLE8_eq_leBytes64]
    exact readSlice_flatMap_leBytes64 r.tableWords idx hidx
  rw [hSlice, val_decodeLE_w64_leBytes64]
  exact hCont

/-- Step a 64-bit `Op.store` into an 8-byte global `ptsTo addr .full bs` (`bs.length = 8`). -/
private theorem wpMidOps_store_glob8 {addrVar valVar : VarId}
    {addr val : BitVec 64} {bs : Bytes} {F : SepProp}
    (hlen : bs.length = 8)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (ptsTo addr .full (leBytes64 val) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full bs ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := midArch arm64V4Arch Φ) (w := .w64)
    (off := 0) (endOff := 8) (newBs := leBytes64 val)
    (by simpa using hAddr) (by rw [hVal, val_encodeLE_w64])
    (AtomSep.Pure.leBytes64_length val) (by change 0 + 8 ≤ _; omega) rfl ?_
  have hEq : bs.take 0 ++ leBytes64 val ++ bs.drop 8 = leBytes64 val := by
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hEq]
  exact hCont

/-- Step a 64-bit `Op.store` into `__libc` (`ptsTo addr .full libcBs`) at offset `off`. -/
private theorem wpMidOps_store_libc {addrVar valVar : VarId}
    {addr val : BitVec 64} {libcBs : Bytes} {off : Nat} {F : SepProp}
    (hBound : off + 8 ≤ libcBs.length)
    (hAddr : (envGet env addrVar).as64 = addr + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (ptsTo addr .full (AtomSep.Pure.writeSlice libcBs off (leBytes64 val)) ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full libcBs ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := midArch arm64V4Arch Φ) (w := .w64)
    (off := off) (endOff := off + 8) (newBs := leBytes64 val)
    hAddr (by rw [hVal, val_encodeLE_w64]) (AtomSep.Pure.leBytes64_length val)
    (by change off + 8 ≤ _; exact hBound) rfl ?_
  rw [take_append_drop_eq_writeSlice _ _ _ (AtomSep.Pure.leBytes64_length val)]
  exact hCont

end MidMemSteppers

/-! ## 4. Context Projections, Callee V4 Specs, & `Arm64ProgLinked` -/

private theorem initLibcCtx_init_libc (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_libcAtom pl :=
  sepConj_elim_left _ _

private theorem initLibcCtx_memset (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded memsetAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem initLibcCtx_init_tls (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
      CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
      GotSlotFrozen pl (.sym "_DYNAMIC" true) :=
  Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_elim_right _ _))))))

private theorem initLibcCtx_init_ssp (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_sspAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))))

private theorem ptsTo_entails_exists_len {addr : BitVec 64} {bs : List (BitVec 8)} {sz : Nat}
    (hlen : bs.length = sz) :
    ptsTo addr .full bs ⊢ ∃ₛ out, ⌜out.length = sz⌝ ∗ ptsTo addr .full out :=
  Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
    (sepExists_intro (fun out => ⌜out.length = sz⌝ ∗ ptsTo addr .full out) bs)

private theorem pack_initLibcGlobalsPost (pl : LinkPlacement)
    {environBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8)}
    (henv : environBs.length = environAtom.size) (hhw : hwcapBs.length = hwcapAtom.size)
    (hsys : sysinfoBs.length = sysinfoAtom.size) (hpf : progFullBs.length = progname_fullAtom.size)
    (hp : progBs.length = prognameAtom.size) (hlibc : libcBs.length = libcAtom.size) :
    ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs) ⊢
      initLibcGlobalsPost pl := by
  unfold initLibcGlobalsPost
  exact sepConj_mono Entails.rfl (sepConj_mono (ptsTo_entails_exists_len henv)
    (sepConj_mono (ptsTo_entails_exists_len hhw) (sepConj_mono (ptsTo_entails_exists_len hsys)
      (sepConj_mono (ptsTo_entails_exists_len hpf)
        (sepConj_mono (ptsTo_entails_exists_len hp) (ptsTo_entails_exists_len hlibc))))))

private theorem unpack_initLibcGlobalsInit (pl : LinkPlacement) (hpl : MuslInitLibcPlacement pl) :
    initLibcGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl := by
  unfold initLibcGlobalsInit RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  rw [hpl.environ_sym, hpl.hwcap_sym, hpl.sysinfo_sym,
    hpl.progname_full_sym, hpl.progname_sym, hpl.libc_sym]
  dsimp only [BssDataAtomInit]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

/-- V4 callee spec for `memset(dst, c, n)` (`ccId = 1`, `stackNeed = 16`). -/
private def initLibcMemsetV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 ret] =>
        ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

/-- Deterministic `__libc` bytes right before `bl __init_tls`. -/
private def initLibcLibcPreTls (sp0 : BitVec 64) (inputs : ProcessInputs) : Bytes :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
      (leBytes64 (execveAuxvPtr sp0 inputs)))
    48 (leBytes64 4096#64)

private theorem initLibcLibcPreTls_props (sp0 : BitVec 64) (inputs : ProcessInputs) :
    let libcBs := initLibcLibcPreTls sp0 inputs
    libcBs.length = libcAtom.size ∧
    AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
    AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 := by
  intro libcBs
  have hcsz : libcAtom.size = 104 := rfl
  have h0len : (List.replicate libcAtom.size 0#8).length = 104 := by simp [hcsz]
  have h1len : (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
      (leBytes64 (execveAuxvPtr sp0 inputs))).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h0len, AtomSep.Pure.leBytes64_length]; decide), h0len]
  have h2len : libcBs.length = 104 := by
    dsimp only [libcBs, initLibcLibcPreTls]
    rw [AtomSep.Pure.writeSlice_length (by rw [h1len, AtomSep.Pure.leBytes64_length]; decide), h1len]
  have h16_0 : AtomSep.Pure.readSlice (List.replicate libcAtom.size 0#8) 0x10 8 =
      leBytes64 0#64 := by decide
  have h40_0 : AtomSep.Pure.readSlice (List.replicate libcAtom.size 0#8) 0x28 8 =
      leBytes64 0#64 := by decide
  refine ⟨h2len, ?_, ?_⟩
  · dsimp only [libcBs, initLibcLibcPreTls]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint
        (by rw [h1len, AtomSep.Pure.leBytes64_length]; decide) (Or.inl (by decide)),
      AtomSep.Pure.readSlice_writeSlice_disjoint
        (by rw [h0len, AtomSep.Pure.leBytes64_length]; decide)
        (Or.inr (by rw [AtomSep.Pure.leBytes64_length]; decide))]
    exact h16_0
  · dsimp only [libcBs, initLibcLibcPreTls]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint
        (by rw [h1len, AtomSep.Pure.leBytes64_length]; decide) (Or.inl (by decide)),
      AtomSep.Pure.readSlice_writeSlice_disjoint
        (by rw [h0len, AtomSep.Pure.leBytes64_length]; decide)
        (Or.inr (by rw [AtomSep.Pure.leBytes64_length]; decide))]
    exact h40_0

/-- V4 callee spec for `__init_tls(aux)` (`ccId = 2`, `stackNeed = 80`), existentially quantifying
    `stackSzBs` in `pre` so `initLibcExt` is a flat 3-callee `Arm64EnvCtx.withCall` chain. -/
private def initLibcTlsV4Spec (pl : LinkPlacement)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxBytes phdrBytes libcBs sysinfoBs : Bytes) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 auxPtr] =>
        ∃ₛ stackSzBs,
          ⌜48 ≤ auxBytes.length ∧
            auxPtr.toNat + auxBytes.length ≤ 2 ^ 64 ∧
            word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
            word64OfBytesLE auxBytes 0x20 = 56#64 ∧
            word64OfBytesLE auxBytes 0x28 = phnum ∧
            phdrBytes.length = 56 * phnum.toNat ∧
            phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
            (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
            (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
            stackSzBs.length = default_stacksizeAtom.size ∧
            libcBs.length = libcAtom.size ∧
            AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
            AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
            sysinfoBs.length = sysinfoAtom.size⌝ ∗
          ptsTo auxPtr .full auxBytes ∗
          ptsTo phdrAddr .discarded phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
          ptsTo (pl.symAddr "__libc") .full libcBs ∗
          ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
          BssDataAtomInit main_tlsAtom pl ∗
          BssDataAtomInit builtin_tlsAtom pl ∗
          tpidrOwn .full oldTp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 auxPtr], [] =>
        ThreadTlsFullOwn 0#64 0#8 0#64 ∗
        ptsTo auxPtr .full auxBytes ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64))
            0 [1#8]) ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs
    | _, _ => ⌜False⌝

/-- V4 callee spec for no-op `__init_ssp(x0)` (`ccId = 2`, `stackNeed = 0`). -/
private def initLibcSspV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun _ => emp
  post := fun _ rets => ⌜rets = []⌝

private def initLibcSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memset"
  | 1 => pl.symAddr "__environ"
  | 2 => pl.symAddr "__libc"
  | 3 => pl.symAddr "__hwcap"
  | 4 => pl.symAddr "__sysinfo"
  | 5 => pl.atomAddr str1_1_off0AtomId
  | 6 => pl.symAddr "__progname_full"
  | 7 => pl.symAddr "__progname"
  | 8 => pl.symAddr "__init_tls"
  | 9 => pl.symAddr "__init_ssp"
  | 10 => pl.atomAddr init_libcAtom.id
  | _ => 0#64

private def initLibcStackOf : SymId → Nat
  | 0 => 16
  | 8 => 80
  | 9 => 0
  | _ => 480

private def initLibcExt (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (oldTp phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : Bytes) : Arm64EnvCtx :=
  let tblFinal := Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable
  let auxBytes := tblFinal.flatMap leBytes64
  let libcBs := initLibcLibcPreTls sp0 inputs
  let sysinfoBs := leBytes64 (tblFinal[32]'(by simp [tblFinal]; decide))
  let e0 := (Arm64EnvCtx.empty (initLibcSymAddr pl) initLibc_ccTable).withCall 0 1 initLibcMemsetV4Spec
  let e1 := e0.withCall 8 2 (initLibcTlsV4Spec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) auxBytes phdrBytes libcBs sysinfoBs)
  e1.withCall 9 2 initLibcSspV4Spec

private def initLibcProg : MidProg :=
  MidProg.add MidProg.empty 10 { fn := initLibc_l2, cc := 0 }

private theorem initLibc_liveVeneers (pl : LinkPlacement) (hpl : MuslInitLibcPlacement pl) :
    initLibcCtx pl ⊢ AtomLiveVeneersLoaded init_libcAtom initLibc_hints pl := by
  refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hkind _ => ?_)
  have hOff : ∀ r ∈ init_libcAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 40 ∨ r.offset = 224 ∨ r.offset = 232 := by decide
  rcases hOff r hr hkind with h | h | h <;> rw [h]
  · exact hpl.ven_memset
  · exact hpl.ven_init_tls
  · exact hpl.ven_init_ssp

private theorem initLibc_tls_fnSpecAt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp phdrAddr phnum : BitVec 64) (auxBytes phdrBytes libcBs sysinfoBs : Bytes)
    (hpl : MuslInitLibcPlacement pl) :
    initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__init_tls")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 80 .sysv)
        (initLibcTlsV4Spec pl oldTp phdrAddr phnum auxBytes phdrBytes libcBs sysinfoBs)) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_aapcs64C 1 0 80)]
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec, initLibcTlsV4Spec]
  have hPull :
      (initLibcCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ∃ₛ stackSzBs,
          ⌜48 ≤ auxBytes.length ∧
            rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
            word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
            word64OfBytesLE auxBytes 0x20 = 56#64 ∧
            word64OfBytesLE auxBytes 0x28 = phnum ∧
            phdrBytes.length = 56 * phnum.toNat ∧
            phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
            (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
            (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
            stackSzBs.length = default_stacksizeAtom.size ∧
            libcBs.length = libcAtom.size ∧
            AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
            AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
            sysinfoBs.length = sysinfoAtom.size⌝ ∗
          ptsTo rb.x0 .full auxBytes ∗
          ptsTo phdrAddr .discarded phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
          ptsTo (pl.symAddr "__libc") .full libcBs ∗
          ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
          BssDataAtomInit main_tlsAtom pl ∗
          BssDataAtomInit builtin_tlsAtom pl ∗
          tpidrOwn .full oldTp) ⊢
      ∃ₛ stackSzBs,
        initLibcCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (staticInitTlsTsdSpec pl oldTp phdrAddr phnum .full auxBytes .discarded phdrBytes
            stackSzBs libcBs .full sysinfoBs).pre rb := by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_mono fun stackSzBs => ?_
    dsimp only [staticInitTlsTsdSpec, staticInitTlsSpec]
    sep_perm
  refine Reaches.mono_pre hPull (Reaches.exists_left fun stackSzBs => ?_)
  exact ((init_tls_tsd_sym_ok (onExit := onExit) oldTp phdrAddr phnum
    .full auxBytes .discarded phdrBytes stackSzBs libcBs .full sysinfoBs
    hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
    hpl.ven_copy_tls hpl.ven_init_tp hpl.ven_set_tp).mono_ctx (initLibcCtx_init_tls pl))
    rb cap hsp hcap

private theorem initLibc_extSound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (oldTp phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : Bytes) (hpl : MuslInitLibcPlacement pl) :
    Arm64ExtSound onExit (initLibcCtx pl)
      (initLibcExt pl sp0 inputs oldTp phdrAddr phnum entryAddr phdrBytes)
      initLibcStackOf .sysv := by
  unfold initLibcExt
  have hMemset : initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "memset")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 16 .sysv) initLibcMemsetV4Spec) :=
    fnSpecAt_of_abiCallOk_v5 (cc := aapcs64CallConv 3 1 0 0 false)
      (callConvToCallSig?_aapcs64C 3 1 16) rfl (Nat.le_refl 16)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      ((memset_uninit_sym_ok (onExit := onExit) hpl.memset_sym).mono_ctx (initLibcCtx_memset pl))
  have hSsp : initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__init_ssp")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 0 .sysv) initLibcSspV4Spec) :=
    fnSpecAt_of_abiCallOk_v5 (cc := aapcs64CallConv 1 0 0 0 false)
      (callConvToCallSig?_aapcs64C 1 0 0) rfl (Nat.le_refl 0)
      (fun _ => Entails.refl _) (fun _ _ => pure_intro rfl)
      ((init_ssp_sym_ok (onExit := onExit) hpl.init_ssp_sym).mono_ctx (initLibcCtx_init_ssp pl))
  refine arm64ExtSound_withCall
    (arm64ExtSound_withCall
      (arm64ExtSound_withCall
        (arm64ExtSound_empty (initLibcSymAddr pl) initLibc_ccTable initLibcStackOf)
        (cc := aapcs64CallConv 3 1 0 0 false) rfl (callConvToCallSig?_aapcs64C 3 1 16) hMemset)
      (cc := aapcs64CallConv 1 0 0 0 false) rfl (callConvToCallSig?_aapcs64C 1 0 80)
      (initLibc_tls_fnSpecAt onExit pl oldTp phdrAddr (BitVec.ofNat 64 phnum) _ phdrBytes _ _ hpl))
    (cc := aapcs64CallConv 1 0 0 0 false) rfl (callConvToCallSig?_aapcs64C 1 0 0) hSsp

private theorem initLibc_progLinked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (oldTp phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : Bytes) (hpl : MuslInitLibcPlacement pl) :
    Arm64ProgLinked onExit (initLibcCtx pl) initLibcProg
      (initLibcExt pl sp0 inputs oldTp phdrAddr phnum entryAddr phdrBytes)
      initLibcStackOf .sysv :=
  arm64ProgLinked_single
    (initLibc_extSound onExit pl sp0 inputs oldTp phdrAddr phnum entryAddr phdrBytes hpl)
    (cc := initLibc_cc) rfl
    fun envCtx hSym hInd hConv hEnvCalls =>
      (initLibc_lowerSoundWith_liveVeneers onExit pl (initLibcCtx pl) envCtx 80
        (fun d => d.stackNeed) (initLibcCtx_init_libc pl) (initLibc_liveVeneers pl hpl)
        (by intro d hd; simp [initLibc_hints] at hd; rcases hd with rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hMem hLu hSig hCall => by
          simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · dsimp only at hLu hSig hCall
            refine ⟨rfl, ?_⟩
            have hFn : initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "memset") (V4CallSpec.toCallSpec sig spec) :=
              hEnvCalls 0 1 calleeCc sig spec hLu hSig hCall
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFn
          · dsimp only at hLu hSig hCall
            refine ⟨rfl, ?_⟩
            have hFn : initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__init_tls") (V4CallSpec.toCallSpec sig spec) :=
              hEnvCalls 8 2 calleeCc sig spec hLu hSig hCall
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFn
          · dsimp only at hLu hSig hCall
            refine ⟨hpl.ndef_init_ssp, ?_⟩
            have hFn : initLibcCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__init_ssp") (V4CallSpec.toCallSpec sig spec) :=
              hEnvCalls 9 2 calleeCc sig spec hLu hSig hCall
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFn)
        (by
          intro desc hMem
          simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rw [hSym]; dsimp only [initLibcExt]
          rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, initLibcSymAddr,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase])
        (hSyms := by
          intro desc hMem
          simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          rw [hSym]; dsimp only [initLibcExt]
          simp [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, initLibcSymAddr,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase, str1_1_off0AtomId])).forget

/-! ## 5. ProofLib V5 Tier-0 (`MidProg`) Proof of `initLibc_l2` -/

private def initLibcV4Spec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0 = execveEnvpPtr sp0 inputs ∧ x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
          phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
          (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsInit pl ∗ tpidrOwn .full oldTp
    | _ => ⌜False⌝
  post := fun _ _ =>
    ThreadTlsFullOwn 0#64 0#8 0#64 ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl

/-- Blocks 14–16–18: `bl __init_tls`, `bl __init_ssp`, non-SUID checks, alloca reclaim, & return. -/
private theorem initLibc_block_tail {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop}
    (hok : InitLibcRunOk r) (hAb0 : ab 0 = r.ab0)
    {environBs hwcapBs progFullBs progBs : Bytes}
    (henvLen : environBs.length = environAtom.size)
    (hhwLen : hwcapBs.length = hwcapAtom.size)
    (hpfLen : progFullBs.length = progname_fullAtom.size)
    (hpLen : progBs.length = prognameAtom.size) :
    let ext := initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes
    let post : List Val → SepProp := fun _ =>
      |==> (midAllocaRes arm64V4Arch.logic initLibc_l2.allocas ab ∗
        ThreadTlsFullOwn 0#64 0#8 0#64 ∗
        ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗
        ptsTo r.phdrAddr .discarded r.phdrBytes ∗ initLibcGlobalsPost r.pl)
    let libcBs := initLibcLibcPreTls r.sp0 r.inputs
    let sysinfoBs := leBytes64 r.sysinfoVal
    (ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
     ptsToUninit r.ab0 48 ∗
     ptsTo (r.pl.symAddr "__default_stacksize") .full r.stackSzBs ∗
     ptsTo (r.pl.symAddr "__environ") .full environBs ∗
     ptsTo (r.pl.symAddr "__hwcap") .full hwcapBs ∗
     ptsTo (r.pl.symAddr "__sysinfo") .full sysinfoBs ∗
     ptsTo (r.pl.symAddr "__progname_full") .full progFullBs ∗
     ptsTo (r.pl.symAddr "__progname") .full progBs ∗
     ptsTo (r.pl.symAddr "__libc") .full libcBs ∗
     BssDataAtomInit main_tlsAtom r.pl ∗
     BssDataAtomInit builtin_tlsAtom r.pl ∗
     tpidrOwn .full r.oldTp ∗
     ptsTo r.phdrAddr .discarded r.phdrBytes ∗
     ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab post post
        (fun o _ => onExit o) 14 [] := by
  intro ext post libcBs sysinfoBs
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, _, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid r.phdrAddr r.phnum r.entryAddr hok.hv
  obtain ⟨hlibc_len, hlibc16, hlibc40⟩ := initLibcLibcPreTls_props r.sp0 r.inputs
  have hAuxLen : 48 ≤ (r.tblFinal.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length, htbl_len]; decide
  have hAuxBound : r.auxBase.toNat + (r.tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [flatMap_leBytes64_length, htbl_len]; exact hok.nw_aux
  have hAux18 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x18 = r.phdrAddr := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 3 (by rw [htbl_len]; decide)).trans htbl3
  have hAux20 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 4 (by rw [htbl_len]; decide)).trans htbl4
  have hAux28 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 r.phnum := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 5 (by rw [htbl_len]; decide)).trans htbl5
  dsimp only [InitLibcRun.tblFinal, InitLibcRun.pairs] at hAuxLen hAuxBound hAux18 hAux20 hAux28
  have hphnum_toNat : (BitVec.ofNat 64 r.phnum).toNat = r.phnum := by
    simp [Nat.mod_eq_of_lt hok.hphnum_lt]
  have hsys_len : sysinfoBs.length = sysinfoAtom.size := by
    dsimp only [sysinfoBs]; exact AtomSep.Pure.leBytes64_length _
  have hlibcFinal_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0 [1#8]).length =
      libcAtom.size := by
    have hcsz : libcAtom.size = 104 := rfl
    have h1 : (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)).length =
        libcBs.length :=
      AtomSep.Pure.writeSlice_length
        (by rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length,
          hlibc_len, hcsz]; decide)
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, hlibc_len, hcsz]; decide), h1, hlibc_len]
  -- Block 14: `bl __init_tls(ab 0 + 48)`
  prog_steps_block
  have hCallTls : arm64V4Arch.hasCall ext 8 2
      (initLibcTlsV4Spec r.pl r.oldTp r.phdrAddr (BitVec.ofNat 64 r.phnum)
        (r.tblFinal.flatMap leBytes64) r.phdrBytes libcBs sysinfoBs) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  let tlsFrame : SepProp :=
    ptsToUninit r.ab0 48 ∗
    ptsTo (r.pl.symAddr "__environ") .full environBs ∗
    ptsTo (r.pl.symAddr "__hwcap") .full hwcapBs ∗
    ptsTo (r.pl.symAddr "__progname_full") .full progFullBs ∗
    ptsTo (r.pl.symAddr "__progname") .full progBs ∗
    ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := initLibcProg) (ext := ext) (F := tlsFrame) rfl hCallTls ?_ ?_
  · dsimp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
      initLibcTlsV4Spec, tlsFrame]
    rw [hAb0]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ r.stackSzBs))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hAuxLen, hAuxBound, hAux18, hAux20, hAux28,
       by rw [hphnum_toNat]; exact hok.hphdr_len,
       by rw [hphnum_toNat]; exact hok.hphdr_bound,
       by rw [hphnum_toNat]; exact hok.hno_tls,
       hok.hbuiltin_bound, hok.hstack_len, hlibc_len, hlibc16, hlibc40, hsys_len⟩
      (Entails.refl _)))
    sep_perm
  intro rets
  cases rets with
  | cons _ _ =>
    dsimp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
      initLibcTlsV4Spec]
    exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  | nil =>
  change (initLibcTlsV4Spec r.pl r.oldTp r.phdrAddr (BitVec.ofNat 64 r.phnum)
      (r.tblFinal.flatMap leBytes64) r.phdrBytes libcBs sysinfoBs).post
      [.int .w64 (ab 0 + 48#64)] [] ∗ tlsFrame ⊢ _
  dsimp only [List.reverse_nil, List.nil_append, initLibcTlsV4Spec, tlsFrame]
  rw [hAb0]
  let postTlsFrame : SepProp :=
    ThreadTlsFullOwn 0#64 0#8 0#64 ∗
    ptsTo r.phdrAddr .discarded r.phdrBytes ∗
    (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (r.pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (r.pl.symAddr "__libc") .full
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0 [1#8]) ∗
    ptsTo (r.pl.symAddr "__sysinfo") .full sysinfoBs ∗
    ptsToUninit r.ab0 48 ∗
    ptsTo (r.pl.symAddr "__environ") .full environBs ∗
    ptsTo (r.pl.symAddr "__hwcap") .full hwcapBs ∗
    ptsTo (r.pl.symAddr "__progname_full") .full progFullBs ∗
    ptsTo (r.pl.symAddr "__progname") .full progBs ∗
    ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr
  refine Entails.trans (Q := ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗ postTlsFrame)
    (by dsimp only [postTlsFrame, InitLibcRun.auxBase, InitLibcRun.tblFinal, InitLibcRun.pairs]; sep_perm) ?_
  -- Load `aux[25]` (`ab 0 + 248`) and call `bl __init_ssp`
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 25) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_ext_call! => _
  -- Non-SUID check 1: `aux[11]` vs `aux[12]`
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 11) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 12) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_steps_block
  rw [htbl_uid]
  prog_branch
  -- Block 15: Non-SUID check 2: `aux[13]` vs `aux[14]`
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 13) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 14) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_steps_block
  rw [htbl_gid]
  prog_branch
  -- Block 16: Non-SUID check 3: `aux[23] == 0`
  prog_steps_block
  refine wpMidOps_load_aux (r := r) htbl_len (idx := 23) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  prog_steps_block
  rw [htbl_sec]
  prog_branch
  -- Block 18: `Term.ret []` — reclaim `aux[38]` alloca and pack `initLibcGlobalsPost`
  prog_steps_block
  have hAux304 : (r.tblFinal.flatMap leBytes64).length = 304 := by
    rw [flatMap_leBytes64_length, htbl_len]; decide
  dsimp only [post, postTlsFrame]
  rw [← hAb0]
  have hReclaim : (ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (r.tblFinal.flatMap leBytes64)) ⊢
      |==> midAllocaRes arm64V4Arch.logic initLibc_l2.allocas ab := by
    refine Entails.trans (sepConj_mono_right _ (stackFrame_ptsTo_to_uninit_len hAux304)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    dsimp only [midAllocaRes]
    rw [show initLibc_l2.allocas = initLibc_l1.allocas from rfl]
    dsimp only [midAllocaResAux, initLibc_l1]
    change _ ⊢ ⌜(ab 0).toNat + 352 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 352 ∗ emp
    rw [sepConj_emp]
    refine pure_sepConj_intro_left (by rw [hAb0]; exact hok.nw_ab0) ?_
    exact Entails.of_eq (ptsToUninit_split (ab 0) 48 304 (by decide)).symm
  refine Entails.trans (Q :=
    (ptsToUninit (ab 0) 48 ∗ ptsTo (ab 0 + 48#64) .full (r.tblFinal.flatMap leBytes64)) ∗
    (ThreadTlsFullOwn 0#64 0#8 0#64 ∗
     ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗
     ptsTo r.phdrAddr .discarded r.phdrBytes ∗
     ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
         ptsTo (r.pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (r.pl.symAddr "__environ") .full environBs ∗
      ptsTo (r.pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (r.pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (r.pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (r.pl.symAddr "__progname") .full progBs ∗
      ptsTo (r.pl.symAddr "__libc") .full
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0 [1#8]))))
    (by dsimp only [InitLibcRun.auxBase]; rw [hAb0]; sep_cancel) ?_
  refine Entails.trans (sepConj_mono hReclaim
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pack_initLibcGlobalsPost r.pl henvLen hhwLen hsys_len hpfLen hpLen hlibcFinal_len))))) ?_
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

/-- Blocks 11–13 (`wpBlockTerm_loop_gen`): basename `'/'` scan over `r.s0 ++ [0#8]`,
    updating `__progname` on each `'/'` and exiting to Block 14 on the trailing `0#8`. -/
private theorem initLibc_block_basename_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post : List Val → SepProp} {F : SepProp}
    (hok : InitLibcRunOk r)
    (hExit14 : ∀ progBs : Bytes, progBs.length = prognameAtom.size →
      (ptsTo (r.pl.symAddr "__progname") .full progBs ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased initLibcProg
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } initLibc_l2 ab post post (fun o _ => onExit o) 14 [])
    (idx : Nat) (hle : idx ≤ r.s0.length) {progBs : Bytes} (hpLen : progBs.length = prognameAtom.size) :
    let ext := initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes
    (ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
     ptsTo (r.pl.symAddr "__progname") .full progBs ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab post post
        (fun o _ => onExit o) 12
        [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
         .int .w64 (r.argv0Ptr + BitVec.ofNat 64 idx)] := by
  intro ext
  let inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ idx' : Nat, ∃ₛ progBs' : Bytes,
      ⌜idx' ≤ r.s0.length ∧ r.s0.length - idx' = m ∧ progBs'.length = prognameAtom.size ∧
        args = [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
                .int .w64 (r.argv0Ptr + BitVec.ofNat 64 idx')]⌝ ∗
      ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
      ptsTo (r.pl.symAddr "__progname") .full progBs' ∗ F
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := initLibc_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    12 inv fun m args ih => by
      refine sepExists_elim fun idx' => sepExists_elim fun progBs' =>
        pure_sepConj_elim_left fun ⟨hle', hm', hpLen', hArgs⟩ => ?_
      subst hArgs
      have hltLen : idx' < (r.s0 ++ [0#8]).length := by simp; omega
      have hNextPtr : r.argv0Ptr + BitVec.ofNat 64 idx' + 1#64 =
          r.argv0Ptr + BitVec.ofNat 64 (idx' + 1) := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      prog_steps_block
      let b := (r.s0 ++ [0#8])[idx']'hltLen
      by_cases hslash : (BitVec.zeroExtend 32 b == 47#32) = true
      · have hlt : idx' < r.s0.length := by
          by_cases hlt' : idx' < r.s0.length
          · exact hlt'
          · have heq : idx' = r.s0.length := by omega
            have hb0 : b = 0#8 := by
              dsimp only [b]; subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
            rw [hb0] at hslash; exact absurd hslash (by decide)
        simp only [b] at hslash
        prog_branch_true by exact hslash
        prog_steps_block
        refine Entails.trans (by sep_perm) (wpMidOps_store_glob8 (addr := r.pl.symAddr "__progname")
          (val := r.argv0Ptr + BitVec.ofNat 64 idx' + 1#64) hpLen'
          (by
            change (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64) +
              (r.pl.symAddr "__progname" &&& 0xfff#64) = r.pl.symAddr "__progname"
            exact bv64_page_add_lo12 _)
          rfl ?_)
        prog_term
        rw [hNextPtr]
        refine Entails.trans ?_ (ih (r.s0.length - (idx' + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (idx' + 1))
        refine Entails.trans ?_ (sepExists_intro _ (leBytes64 (r.argv0Ptr + BitVec.ofNat 64 (idx' + 1))))
        refine pure_sepConj_intro_left
          ⟨by omega, rfl, AtomSep.Pure.leBytes64_length _, rfl⟩ (by sep_perm)
      · simp only [b] at hslash
        prog_branch_false by exact Bool.eq_false_iff.mpr hslash
        prog_steps_block
        by_cases heq : idx' = r.s0.length
        · have hb0 : (r.s0 ++ [0#8])[idx']'hltLen = 0#8 := by
            subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
          rw [hb0]
          prog_branch_false by decide
          exact Entails.trans (sepConj_elim_right _ _) (hExit14 progBs' hpLen')
        · have hlt : idx' < r.s0.length := by omega
          have hb : (r.s0 ++ [0#8])[idx']'hltLen = r.s0[idx']'hlt := List.getElem_append_left hlt
          have hnz : r.s0[idx']'hlt ≠ 0#8 := fun h => hok.hs0_nn (h ▸ List.getElem_mem hlt)
          rw [hb]
          prog_branch_true by simpa using trunc32_zext64_zext8_ne_zero hnz
          rw [hNextPtr]
          refine Entails.trans ?_ (ih (r.s0.length - (idx' + 1)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (idx' + 1))
          refine Entails.trans ?_ (sepExists_intro _ progBs')
          refine pure_sepConj_intro_left ⟨by omega, rfl, hpLen', rfl⟩ (Entails.refl _)
  refine Entails.trans ?_ (hLoop (r.s0.length - idx) _)
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ progBs)
  exact pure_sepConj_intro_left ⟨hle, rfl, hpLen, rfl⟩ (Entails.refl _)

/-- Blocks 4–6 (`wpBlockTerm_loop_gen`): `auxv` scan populating `ptsTo r.auxBase .full`
    via `Pure.scanAuxvPairs` and exiting to Block 7 with `r.tblFinal`. -/
private theorem initLibc_block_auxv_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post : List Val → SepProp} {F : SepProp}
    (hok : InitLibcRunOk r)
    (hExit7 :
      (ptsTo r.sp0 .discarded r.tableBytes ∗
       ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased initLibcProg
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } initLibc_l2 ab post post (fun o _ => onExit o) 7
          [.int .w64 r.argv0Ptr])
    {k : Nat} (hk : k < r.pairs.length) {tbl : List (BitVec 64)}
    (htbl : tbl.length = Pure.auxCnt)
    (hscan : Pure.scanAuxvPairs (r.pairs.drop k) tbl = r.tblFinal) :
    let ext := initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes
    (ptsTo r.sp0 .discarded r.tableBytes ∗
     ptsTo r.auxBase .full (tbl.flatMap leBytes64) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab post post
        (fun o _ => onExit o) 4
        [.int .w64 r.argv0Ptr,
         .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))),
         .int .w64 (r.pairs[k]'hk).1,
         .int .w64 r.auxBase] := by
  intro ext
  let inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ k' : Nat, ∃ₛ tbl' : List (BitVec 64),
      ∃ₛ hk' : k' < r.pairs.length,
        ⌜r.pairs.length - (k' + 1) = m ∧ tbl'.length = Pure.auxCnt ∧
          Pure.scanAuxvPairs (r.pairs.drop k') tbl' = r.tblFinal ∧
          args = [.int .w64 r.argv0Ptr,
                  .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1))),
                  .int .w64 (r.pairs[k']'hk').1,
                  .int .w64 r.auxBase]⌝ ∗
        ptsTo r.sp0 .discarded r.tableBytes ∗
        ptsTo r.auxBase .full (tbl'.flatMap leBytes64) ∗ F
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := initLibc_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    4 inv fun m args ih => by
      refine sepExists_elim fun k' => sepExists_elim fun tbl' =>
        sepExists_elim fun hk' =>
        pure_sepConj_elim_left fun ⟨hm', htbl', hscan', hArgs⟩ => ?_
      subst hArgs
      let e := r.pairs[k']'hk'
      let tblNext := Pure.updateAuxSlot tbl' e.1 e.2
      have hStep6 :
          (ptsTo r.sp0 .discarded r.tableBytes ∗
           ptsTo r.auxBase .full (tblNext.flatMap leBytes64) ∗ F) ⊢
            wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
              (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab post post
              (fun o _ => onExit o) 6
              [.int .w64 r.argv0Ptr,
               .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1))),
               .int .w64 r.auxBase] := by
        prog_steps_block
        by_cases hlast : k' + 1 = r.pairs.length
        · obtain ⟨hidx, hword⟩ := execveTableWords_auxv_null r.inputs r.phdrAddr r.phnum r.entryAddr
          refine wpMidOps_load_table (r := r) hidx
            (by
              change r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1)) = _
              dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              dsimp only [InitLibcRun.pairs] at hlast
              exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
          rw [hword]
          prog_steps_block
          have hFinal : tblNext = r.tblFinal := by
            rw [← hscan', List.drop_eq_getElem_cons hk', Pure.scanAuxvPairs_cons,
              List.drop_eq_nil_of_le (by omega), Pure.scanAuxvPairs_nil]
          rw [hFinal]
          exact hExit7
        · have hk1 : k' + 1 < r.pairs.length := by omega
          obtain ⟨hidx, hword⟩ := execveTableWords_auxv_tag r.inputs r.phdrAddr r.phnum r.entryAddr hk1
          refine wpMidOps_load_table (r := r) hidx
            (by
              change r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1)) = _
              dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              dsimp only [InitLibcRun.pairs] at hlast
              exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
          rw [hword]
          prog_steps_block
          have hnz : (r.pairs[k' + 1]'hk1).1 ≠ 0#64 :=
            execveAuxvEntries_tag_ne_zero r.phdrAddr 56 r.phnum r.entryAddr hok.hv.2.1.1 _
              (List.getElem_mem hk1)
          prog_branch_true by simpa using bne_iff_ne.mpr hnz
          have hptr : r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1)) + 0x10#64 =
              r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1 + 1)) := by
            rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
              ← BitVec.ofNat_add]
            exact congrArg (r.auxvPtr + BitVec.ofNat 64 ·) (by omega)
          rw [hptr]
          have hscanNext : Pure.scanAuxvPairs (r.pairs.drop (k' + 1)) tblNext = r.tblFinal := by
            rw [← hscan', List.drop_eq_getElem_cons hk', Pure.scanAuxvPairs_cons]
          refine Entails.trans ?_ (ih (r.pairs.length - (k' + 1 + 1)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (k' + 1))
          refine Entails.trans ?_ (sepExists_intro _ tblNext)
          refine Entails.trans ?_ (sepExists_intro _ hk1)
          exact pure_sepConj_intro_left ⟨rfl, by simp [tblNext, htbl'], hscanNext, rfl⟩ (Entails.refl _)
      -- Block 4: compare `e.1` against `0x25#64`
      prog_steps_block
      by_cases hgt : 0x25#64 < e.1
      · prog_branch_true by simpa [BitVec.ult, BitVec.lt_def] using hgt
        have hnot_lt : ¬ e.1.toNat < Pure.auxCnt :=
          mt (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mpr (BitVec.not_le.mpr hgt)
        have hupd : tblNext = tbl' := by simp [tblNext, Pure.updateAuxSlot, hnot_lt]
        rw [hupd] at hStep6
        exact hStep6
      · prog_branch_false by simpa [BitVec.ult, BitVec.lt_def] using hgt
        have hlt : e.1.toNat < Pure.auxCnt :=
          (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mp (BitVec.not_lt.mp hgt)
        have hupd : tblNext = tbl'.set e.1.toNat e.2 := by simp [tblNext, Pure.updateAuxSlot, hlt]
        -- Block 5: load `e.2` from `r.tableBytes`, store into `aux[e.1]`
        prog_steps_block
        obtain ⟨hidxVal, hwordVal⟩ := execveTableWords_auxv_val r.inputs r.phdrAddr r.phnum r.entryAddr hk'
        refine wpMidOps_load_table (r := r) hidxVal
          (by
            change (r.auxvPtr + BitVec.ofNat 64 (16 * (k' + 1))) + 0xfffffffffffffff8#64 = _
            dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
            rw [BitVec.add_assoc, BitVec.add_assoc]
            have h1 : BitVec.ofNat 64 (16 * (k' + 1)) = BitVec.ofNat 64 (16 * k' + 8) + 8#64 := by
              rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have h2 : (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 := by decide
            rw [h1, BitVec.add_assoc, h2, BitVec.add_zero, ← BitVec.ofNat_add]
            exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
        rw [hwordVal]
        prog_steps_block
        refine Entails.trans (by sep_perm) (wpMidOps_store_aux (r := r) htbl' hlt
          (by
            change r.auxBase + (e.1 <<< (3#64 : BitVec 64).toNat) =
              r.auxBase + BitVec.ofNat 64 (8 * e.1.toNat)
            rw [show (3#64 : BitVec 64).toNat = 3 from rfl, bv_shiftLeft3_eq_ofNat_mul8 hlt])
          rfl ?_)
        prog_term
        rw [← hupd]
        exact Entails.trans (by sep_perm) hStep6
  refine Entails.trans ?_ (hLoop (r.pairs.length - (k + 1)) _)
  refine Entails.trans ?_ (sepExists_intro _ k)
  refine Entails.trans ?_ (sepExists_intro _ tbl)
  refine Entails.trans ?_ (sepExists_intro _ hk)
  exact pure_sepConj_intro_left ⟨rfl, htbl, hscan, rfl⟩ (Entails.refl _)

/-- Block 1 (`wpBlockTerm_loop_gen`): `envp` null-terminator scan over `r.tableBytes`,
    exiting to Block 2 with `r.auxvPtr`. -/
private theorem initLibc_block_envp_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post : List Val → SepProp} {F : SepProp}
    (hok : InitLibcRunOk r)
    (hExit2 :
      (ptsTo r.sp0 .discarded r.tableBytes ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased initLibcProg
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes)
          { tlsBase := 0#64 } initLibc_l2 ab post post (fun o _ => onExit o) 2
          [.int .w64 r.argv0Ptr, .int .w64 r.auxvPtr])
    (j : Nat) (hle : j ≤ r.inputs.envp.length) :
    let ext := initLibcExt r.pl r.sp0 r.inputs r.oldTp r.phdrAddr r.phnum r.entryAddr r.phdrBytes
    (ptsTo r.sp0 .discarded r.tableBytes ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab post post
        (fun o _ => onExit o) 1
        [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * j))] := by
  intro ext
  let inv : Nat → List Val → SepProp := fun m args =>
    ∃ₛ j' : Nat,
      ⌜j' ≤ r.inputs.envp.length ∧ r.inputs.envp.length - j' = m ∧
        args = [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * j'))]⌝ ∗
      ptsTo r.sp0 .discarded r.tableBytes ∗ F
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 }) (fn := initLibc_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
    1 inv fun m args ih => by
      refine sepExists_elim fun j' => pure_sepConj_elim_left fun ⟨hle', hm', hArgs⟩ => ?_
      subst hArgs
      prog_steps_block
      by_cases hj : j' = r.inputs.envp.length
      · subst hj
        obtain ⟨hidx, hword⟩ := execveTableWords_envp_null r.inputs r.phdrAddr r.phnum r.entryAddr
        refine wpMidOps_load_table (r := r) hidx
          (by
            change r.envpPtr + BitVec.ofNat 64 (8 * r.inputs.envp.length) = _
            dsimp only [InitLibcRun.envpPtr, execveEnvpPtr]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
        rw [hword]
        prog_steps_block
        have hauxv : r.envpPtr + BitVec.ofNat 64 (8 * r.inputs.envp.length) + 8#64 = r.auxvPtr := by
          dsimp only [InitLibcRun.envpPtr, InitLibcRun.auxvPtr, execveEnvpPtr, execveAuxvPtr]
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add]
          exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)
        rw [hauxv]
        exact hExit2
      · have hjlt : j' < r.inputs.envp.length := by omega
        obtain ⟨hidx, hword⟩ := execveTableWords_envp_getElem r.inputs r.phdrAddr r.phnum r.entryAddr hjlt
        refine wpMidOps_load_table (r := r) hidx
          (by
            change r.envpPtr + BitVec.ofNat 64 (8 * j') = _
            dsimp only [InitLibcRun.envpPtr, execveEnvpPtr]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
        rw [hword]
        prog_steps_block
        prog_branch_true by simpa using bne_iff_ne.mpr (execveEnvpAddr_ne_zero hok.hv hjlt)
        have hnext : r.envpPtr + BitVec.ofNat 64 (8 * j') + 8#64 =
            r.envpPtr + BitVec.ofNat 64 (8 * (j' + 1)) := by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add]
          exact congrArg (r.envpPtr + BitVec.ofNat 64 ·) (by omega)
        rw [hnext]
        refine Entails.trans ?_ (ih (r.inputs.envp.length - (j' + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (j' + 1))
        exact pure_sepConj_intro_left ⟨by omega, rfl, rfl⟩ (Entails.refl _)
  refine Entails.trans ?_ (hLoop (r.inputs.envp.length - j) _)
  refine Entails.trans ?_ (sepExists_intro _ j)
  exact pure_sepConj_intro_left ⟨hle, rfl, rfl⟩ (Entails.refl _)

/-- Full Tier-0 `wpProgCall` proof for `initLibc_l2` (Blocks 0–18). -/
private theorem initLibc_wpProgCall (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) (args : List Val) :
    let ext := initLibcExt pl sp0 inputs oldTp phdrAddr phnum entryAddr phdrBytes
    let v4Spec := initLibcV4Spec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp
    v4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        10 0 args (v4Spec.post args) := by
  intro ext v4Spec
  dsimp only [v4Spec, initLibcV4Spec]
  split
  · rename_i x0 x1
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hphnum_lt, hphdr_len, hphdr_bound, hno_tls⟩ => ?_
    subst hx0; subst hx1
    -- Unpack `ExecveStackLayout`, `initLibcGlobalsInit`, and `ptsTo_noWrap` bounds
    have hEx := Entails.of_eq (pers_dup (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr))
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hEx (sepConj_mono_left _
      (Entails.trans hEx (sepConj_mono_left _
        (Entails.trans hEx (sepConj_mono_left _ ExecveStackLayout.valid_and_sp))))))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (sepConj_mono_right _ ExecveStackLayout.table_ptsTo)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_right _ ExecveStackLayout.argv0_cstr_ptsTo))) ?_
    refine Entails.trans (Q :=
      ⌜inputs.Valid ∧ sp0 = execveInitialSp inputs ∧ sp0.toNat % 16 = 0⌝ ∗
      (∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8])) ∗
      ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
      initLibcGlobalsInit pl ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hv, hsp0, _⟩ => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s0 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hs0_nn, hargv0_nz⟩ => ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (unpack_initLibcGlobalsInit pl hpl)))) ?_
    refine Entails.trans (Q :=
      (∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl) ∗
      ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
      ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun stackSzBs => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hstack_len => ?_
    refine Entails.trans (Q :=
      ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
      ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
      (ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
       ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
       BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
       ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
       ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono ptsTo_noWrap (sepConj_mono_left _ ptsTo_noWrap)) ?_
    refine Entails.trans (Q :=
      ⌜(execveArgvStrBase inputs).toNat + (s0 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
      ⌜sp0.toNat + ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)).length ≤ 2 ^ 64⌝ ∗
      (ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
       ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
       ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
       ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
       ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
       BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
       ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
       ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun nw_argv0 => pure_sepConj_elim_left fun nw_table => ?_
    -- Enter `initLibc_l2` and split the 352-byte stack alloca into `[48, 304]`
    prog_inline; intro ab _
    -- Extract `ab 0 + 352 ≤ 2 ^ 64` from `midAllocaRes`
    refine Entails.trans (sepConj_mono_right _ (by
      dsimp only [midAllocaRes]
      rw [show initLibc_l2.allocas = initLibc_l1.allocas from rfl]
      dsimp only [midAllocaResAux, initLibc_l1]
      change (⌜(ab 0).toNat + 352 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 352 ∗ emp) ⊢ _
      rw [sepConj_emp]
      exact Entails.refl _)) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 352 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun nw_ab0 => ?_
    let r : InitLibcRun :=
      { pl, sp0, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldTp, s0, ab0 := ab 0, stackSzBs }
    have hok : InitLibcRunOk r :=
      ⟨hv, hsp0, hphnum_lt, hphdr_len, hphdr_bound, hno_tls, hs0_nn, hargv0_nz,
       hstack_len, hpl.builtin_tls_bound, nw_table, nw_argv0, nw_ab0⟩
    have hSplit : ptsToUninit (ab 0) 352 =
        (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 304) :=
      ptsToUninit_split (ab 0) 48 304 (by decide)
    rw [hSplit]
    -- Block 0: `bl memset(ab 0 + 48, 0, 304)` + store `envp` to `__environ`
    prog_steps_block
    have hCallMemset : arm64V4Arch.hasCall ext 0 1 initLibcMemsetV4Spec :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    let memsetFrame : SepProp :=
      ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
      ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
      ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
      BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp ∗
      ptsToUninit (ab 0) 48
    refine wpProgOps_call_ext (A := arm64V4Arch) (P := initLibcProg) (ext := ext) (F := memsetFrame) rfl hCallMemset ?_ ?_
    · dsimp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, initLibcMemsetV4Spec, memsetFrame]
      have hNwAux : (ab 0 + 48#64).toNat + (304#64 : BitVec 64).toNat ≤ 2 ^ 64 := hok.nw_aux
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hNwAux (Entails.refl _)))
      change _ ⊢ ptsToUninit (ab 0 + 48#64) 304 ∗ _
      sep_cancel
    intro rets
    change (initLibcMemsetV4Spec.post
      [.int .w64 (ab 0 + 48#64), .int .w64 0#64, .int .w64 304#64] rets ∗ memsetFrame) ⊢ _
    dsimp only [initLibcMemsetV4Spec]
    cases rets with
    | nil => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | cons r0 tail =>
    cases tail with
    | cons _ _ =>
      split
      · simp_all
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | nil =>
    cases r0 with
    | v128 _ => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | bool _ => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | int w rv =>
    cases w with
    | w8 => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | w16 => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | w32 => change (⌜False⌝ ∗ _) ⊢ _; exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | w64 =>
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine Entails.trans
      (Q := ⌜rv = ab 0 + 48#64⌝ ∗
        ptsTo (ab 0 + 48#64) .full (List.replicate (304#64 : BitVec 64).toNat (BitVec.truncate 8 0#64)) ∗
        memsetFrame)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    let tlsRest : SepProp :=
      ptsTo (r.pl.symAddr "__default_stacksize") .full r.stackSzBs ∗
      BssDataAtomInit main_tlsAtom r.pl ∗ BssDataAtomInit builtin_tlsAtom r.pl ∗
      ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗
      ptsTo r.phdrAddr .discarded r.phdrBytes ∗ tpidrOwn .full r.oldTp ∗
      ptsToUninit r.ab0 48
    let globsInit : SepProp :=
      ptsTo (r.pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (r.pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗ tlsRest
    refine Entails.trans
      (Q := ptsTo (r.pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo r.sp0 .discarded r.tableBytes ∗
        ptsTo r.auxBase .full (Pure.initAuxTable.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗ globsInit)
      (by
        dsimp only [memsetFrame, globsInit, tlsRest, r, InitLibcRun.auxBase, InitLibcRun.argv0Ptr,
          InitLibcRun.tableBytes, InitLibcRun.tableWords]
        change (ptsTo (ab 0 + 48#64) .full (List.replicate 304 0#8) ∗ _) ⊢ _
        rw [← initAuxTable_flatMap_leBytes64]
        sep_perm) ?_
    prog_steps_block
    refine wpMidOps_store_glob8 (addr := r.pl.symAddr "__environ")
      (val := r.envpPtr) (by simp [environAtom])
      rfl (by simp [envGet, r, InitLibcRun.envpPtr]) ?_
    prog_term; prog_term
    -- Block 1: `envp` null-terminator scan loop
    refine Entails.trans
      (Q := ptsTo r.sp0 .discarded r.tableBytes ∗
        ptsTo (r.pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        ptsTo r.auxBase .full (Pure.initAuxTable.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ globsInit)
      (by sep_perm) ?_
    have hEnvp0 : r.envpPtr + BitVec.ofNat 64 (8 * 0) = execveEnvpPtr sp0 inputs := by
      simp [r, InitLibcRun.envpPtr]
    rw [← hEnvp0]
    refine initLibc_block_envp_loop (r := r) (ab := ab) (onExit := onExit) hok ?_ 0 (Nat.zero_le _)
    -- Block 2: store `r.auxvPtr` to `__libc + 8`, load `pairs[0].1`
    prog_steps_block
    refine Entails.trans
      (Q := ptsTo (r.pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        ptsTo r.sp0 .discarded r.tableBytes ∗
        ptsTo r.auxBase .full (Pure.initAuxTable.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ globsInit)
      (by sep_perm) ?_
    refine wpMidOps_store_libc (addr := r.pl.symAddr "__libc")
      (val := r.auxvPtr) (off := 8) (by simp [libcAtom])
      rfl rfl ?_
    prog_steps_block
    have h0 : 0 < r.pairs.length := by simp [InitLibcRun.pairs]; omega
    obtain ⟨hidx0, hword0⟩ := execveTableWords_auxv_tag r.inputs r.phdrAddr r.phnum r.entryAddr h0
    refine Entails.trans
      (Q := ptsTo r.sp0 .discarded r.tableBytes ∗
        ptsTo r.auxBase .full (Pure.initAuxTable.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ globsInit)
      (by sep_perm) ?_
    refine wpMidOps_load_table (r := r) hidx0
      (by simp [InitLibcRun.auxvPtr, execveAuxvPtr]) ?_
    rw [hword0]
    prog_steps_block
    have hnz0 : (r.pairs[0]'h0).1 ≠ 0#64 :=
      execveAuxvEntries_tag_ne_zero r.phdrAddr 56 r.phnum r.entryAddr hok.hv.2.1.1 _
        (List.getElem_mem h0)
    prog_branch_false by simp [beq_eq_false_iff_ne.mpr hnz0]
    -- Block 3: compute `ab 0 + 48`, branch to Block 4 (`auxv` loop)
    prog_steps_block
    refine initLibc_block_auxv_loop (r := r) (ab := ab) (onExit := onExit) hok ?_ h0
      Pure.initAuxTable_length (by simp [InitLibcRun.tblFinal])
    -- Blocks 7–11: `__hwcap`, optional `__sysinfo`, `__libc.page_size = 4096`, `__progname_full`, `__progname`
    obtain ⟨htbl_len, _, _, _, htbl6, _, _, _⟩ :=
      aux_table_slots_of_valid r.phdrAddr r.phnum r.entryAddr hok.hv
    let finalPost : List Val → SepProp := fun _ =>
      |==> (midAllocaRes arm64V4Arch.logic initLibc_l2.allocas ab ∗
        ThreadTlsFullOwn 0#64 0#8 0#64 ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl)
    have hStep10 :
        (ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
         ptsTo (r.pl.symAddr "__libc") .full
           (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
         ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
         ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
         ptsTo (r.pl.symAddr "__sysinfo") .full
           (leBytes64 (r.tblFinal[32]'(by rw [htbl_len]; decide))) ∗
         ptsTo (r.pl.symAddr "__hwcap") .full
           (leBytes64 (r.tblFinal[16]'(by rw [htbl_len]; decide))) ∗
         ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗
         ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗ tlsRest) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased initLibcProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } initLibc_l2 ab finalPost finalPost
            (fun o _ => onExit o) 10 [.int .w64 r.argv0Ptr] := by
      have hnz : (r.argv0Ptr == 0#64) = false := beq_eq_false_iff_ne.mpr hok.hargv0_nz
      prog_steps_block
      refine wpMidOps_load_aux (r := r) htbl_len (idx := 31) (by decide)
        (by simp [envGet, Val.as64, InitLibcRun.auxBase, r, BitVec.add_assoc]) ?_
      prog_steps_block
      refine wpMidOps_load_aux (r := r) htbl_len (idx := 6) (by decide)
        (by simp [envGet, Val.as64, InitLibcRun.auxBase, r, BitVec.add_assoc]) ?_
      prog_steps_block
      have hLibc1Len : (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
          (leBytes64 r.auxvPtr)).length = 104 := by
        have h0l : (List.replicate libcAtom.size 0#8).length = 104 := by simp [libcAtom]
        rw [AtomSep.Pure.writeSlice_length (by rw [h0l, AtomSep.Pure.leBytes64_length]; decide), h0l]
      refine Entails.trans
        (Q := ptsTo (r.pl.symAddr "__libc") .full
            (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
          ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
          ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
          ptsTo (r.pl.symAddr "__sysinfo") .full
            (leBytes64 (r.tblFinal[32]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__hwcap") .full
            (leBytes64 (r.tblFinal[16]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ tlsRest)
        (by sep_perm) ?_
      refine wpMidOps_store_libc (addr := r.pl.symAddr "__libc")
        (val := 4096#64) (off := 48) (by rw [hLibc1Len]; decide)
        rfl (by simp [envGet, htbl6]) ?_
      prog_steps_block
      refine Entails.trans
        (Q := ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
          ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
          ptsTo (r.pl.symAddr "__libc") .full (initLibcLibcPreTls r.sp0 r.inputs) ∗
          ptsTo (r.pl.symAddr "__sysinfo") .full
            (leBytes64 (r.tblFinal[32]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__hwcap") .full
            (leBytes64 (r.tblFinal[16]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ tlsRest)
        (by dsimp only [initLibcLibcPreTls, r]; sep_perm) ?_
      refine wpMidOps_store_glob8 (addr := r.pl.symAddr "__progname_full")
        (val := r.argv0Ptr) (by simp [progname_fullAtom])
        rfl (by simp [envGet, hnz]) ?_
      prog_steps_block
      prog_branch_false by simp [hnz]
      -- Block 11: store `__progname`, branch to Block 12
      refine Entails.trans
        (Q := ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
          ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
          ptsTo (r.pl.symAddr "__libc") .full (initLibcLibcPreTls r.sp0 r.inputs) ∗
          ptsTo (r.pl.symAddr "__sysinfo") .full
            (leBytes64 (r.tblFinal[32]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__hwcap") .full
            (leBytes64 (r.tblFinal[16]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__progname_full") .full (leBytes64 r.argv0Ptr) ∗
          ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ tlsRest)
        (by sep_perm) ?_
      refine wpMidOps_store_glob8 (addr := r.pl.symAddr "__progname")
        (val := r.argv0Ptr) (by simp [prognameAtom])
        (by
          change (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64) +
            (r.pl.symAddr "__progname" &&& 0xfff#64) = r.pl.symAddr "__progname"
          exact bv64_page_add_lo12 _)
        (by simp [envGet, hnz]) ?_
      prog_term; prog_term
      -- Block 12: basename `'/'` scan loop → Block 14 tail
      let tailF : SepProp :=
        ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__libc") .full (initLibcLibcPreTls r.sp0 r.inputs) ∗
        ptsTo (r.pl.symAddr "__sysinfo") .full (leBytes64 r.sysinfoVal) ∗
        ptsTo (r.pl.symAddr "__hwcap") .full (leBytes64 r.hwcapVal) ∗
        ptsTo (r.pl.symAddr "__progname_full") .full (leBytes64 r.argv0Ptr) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗ tlsRest
      refine Entails.trans
        (Q := ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗
          ptsTo (r.pl.symAddr "__progname") .full (leBytes64 r.argv0Ptr) ∗ tailF)
        (by
          dsimp only [tailF]
          have h32 : r.tblFinal[32]'(by rw [htbl_len]; decide) = r.sysinfoVal := rfl
          have h16 : r.tblFinal[16]'(by rw [htbl_len]; decide) = r.hwcapVal := rfl
          rw [h32, h16]; sep_perm) ?_
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have h12 := initLibc_block_basename_loop (r := r) (ab := ab) (onExit := onExit)
        (post := finalPost) (F := tailF) hok
        (fun progBs hpLen =>
          Entails.trans (by dsimp only [tailF, tlsRest]; sep_perm)
            (initLibc_block_tail (r := r) (ab := ab) (onExit := onExit) hok rfl
              (environBs := leBytes64 r.envpPtr)
              (hwcapBs := leBytes64 r.hwcapVal)
              (progFullBs := leBytes64 r.argv0Ptr)
              (progBs := progBs)
              (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
              (AtomSep.Pure.leBytes64_length _) hpLen))
        0 (Nat.zero_le _) (AtomSep.Pure.leBytes64_length r.argv0Ptr)
      rw [BitVec.add_zero] at h12
      exact h12
    -- Block 7: load `aux[16]`, `aux[32]`, store `__hwcap`, conditional `__sysinfo`
    prog_steps_block
    refine Entails.trans
      (Q := ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
        ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗
        ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗ tlsRest)
      (by dsimp only [globsInit]; sep_cancel) ?_
    refine wpMidOps_load_aux (r := r) htbl_len (idx := 16) (by decide)
      (by simp [envGet, Val.as64, InitLibcRun.auxBase, r, BitVec.add_assoc]) ?_
    prog_steps_block
    refine wpMidOps_load_aux (r := r) htbl_len (idx := 32) (by decide)
      (by simp [envGet, Val.as64, InitLibcRun.auxBase, r, BitVec.add_assoc]) ?_
    prog_steps_block
    refine Entails.trans
      (Q := ptsTo (r.pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
        ptsTo (r.pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
        ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗
        ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗ tlsRest)
      (by sep_perm) ?_
    refine wpMidOps_store_glob8 (addr := r.pl.symAddr "__hwcap")
      (val := r.tblFinal[16]'(by rw [htbl_len]; decide)) (by simp [hwcapAtom])
      rfl rfl ?_
    prog_steps_block
    by_cases hsys0 : (r.tblFinal[32]'(by rw [htbl_len]; decide) == 0#64) = true
    · prog_branch_true by simpa using hsys0
      have hSysEq : List.replicate sysinfoAtom.size 0#8 =
          leBytes64 (r.tblFinal[32]'(by rw [htbl_len]; decide)) := by
        rw [beq_iff_eq.mp hsys0]; decide
      rw [hSysEq]
      exact Entails.trans (by sep_perm) hStep10
    · prog_branch_false by simpa using hsys0
      -- Block 8: store `__sysinfo`, branch to Block 10
      prog_steps_block
      refine Entails.trans
        (Q := ptsTo (r.pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
          ptsTo r.auxBase .full (r.tblFinal.flatMap leBytes64) ∗
          ptsTo (r.pl.symAddr "__libc") .full
            (AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 r.auxvPtr)) ∗
          ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo (r.pl.symAddr "__hwcap") .full
            (leBytes64 (r.tblFinal[16]'(by rw [htbl_len]; decide))) ∗
          ptsTo (r.pl.symAddr "__environ") .full (leBytes64 r.envpPtr) ∗
          ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8]) ∗ tlsRest)
        (by sep_perm) ?_
      refine wpMidOps_store_glob8 (addr := r.pl.symAddr "__sysinfo")
        (val := r.tblFinal[32]'(by rw [htbl_len]; decide)) (by simp [sysinfoAtom])
        rfl rfl ?_
      prog_term; prog_term
      exact Entails.trans (by sep_perm) hStep10
  · exact pure_elim False.elim

/-! ## 6. Top-Level Assembly (`init_libc_atom_ok` & `@[fn_spec "__init_libc"]`) -/

public section

/-- TSD-aware `init_libcAtom` (`__init_libc`) contract retaining `ThreadTlsFullOwn 0#64 0#8 0#64`. -/
theorem init_libc_tsd_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (initLibcTsdSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  have hAbi : AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (V4CallSpec.toAbiSpec initLibc_cc 480
        (initLibcV4Spec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp)) .sysv :=
    abiCallOk_of_wpProgCall_noTpidr
      (initLibc_progLinked onExit pl sp0 inputs oldTp phdrAddr phnum entryAddr phdrBytes hpl)
      (sym := 10) (ccId := 0) (cc := initLibc_cc) (sig := CallSig.c 2 0 480 .sysv)
      rfl (callConvToCallSig?_aapcs64C 2 0 480)
      (initLibc_wpProgCall onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl)
  exact AbiCallOk.conseq (Nat.le_refl 480) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__init_libc"]
theorem init_libc_tsd_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcCtx pl)
      (initLibcTsdSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_tsd_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl

/-- `init_libcAtom` (`__init_libc`) satisfies `initLibcSpec`. -/
theorem init_libc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) :=
  AbiCallOk.conseq
    (spec := initLibcTsdSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp)
    (spec' := initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp)
    (Nat.le_refl 480) (fun _ => Entails.refl _)
    (fun _ _ => by
      dsimp only [initLibcTsdSpec, initLibcSpec]
      exact sepConj_mono_left _ (threadTlsFullOwn_to_errnoOwn 0#64 0#8 0#64))
    (init_libc_tsd_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl)

@[fn_spec "__init_libc"]
theorem init_libc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcCtx pl)
      (initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl

end

end VerifiedLibraries.Musl
