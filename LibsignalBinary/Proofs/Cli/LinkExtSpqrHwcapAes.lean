/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit
import LibsignalBinary.Proofs.Crypto.Aes.CbcEnc

/-!
# `ErrnoOwn`-Free `getauxval(AT_HWCAP)`, `SpqrCpuInitDeps`, & AES-256-CBC (`Cli.LinkExtSpqrHwcapAes`)

Proves stripped-safe hardware feature detection (`AT_HWCAP = 0x2319fb#64`) and full-range
(`MAX_MALLOC_REQ`) hardware AES-256-CBC-PKCS#7 encryption (`0` `MuslRustLeavesPlacement` /
`MuslRustLeavesCtx` assumptions) for [LibsignalBinary](../../../README.md):
1. `cli_getauxval_hwcap_emp_ok`: `ErrnoOwn`-free `getauxval_hwcap()` contract (`hwcapCallSpec 0x2319fb#64 32 emp emp`).
2. `cli_spqrCpuInitDeps`: `SpqrCpuInitDeps` (`AT_HWCAP = 0x2319fb#64`, `emp` pre/post) for SPQR GF16/Poly calls.
3. `cli_features_aes_init_inner_hw_ok`: `features_aes::init_get::init_inner` contract (`ErrnoOwn` framed).
4. `cli_aes256_cbc_encrypt_ok`: hardware AES-256-CBC-PKCS#7 encryption matching `CliSpqrSendExtDeps.aes256_cbc_encrypt_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  CodeAtomLoaded AbiSpec AbiCallOk Reaches MachineRegs CalleeSavedPreserved
  StackBelow regsOwn GName
  ptsTo_append pers_dup
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left subPState
  step_atom_tail_jump26_conseq)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveAuxvPtr)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open VerifiedLibraries.MuslRust (ErrnoOwn LibcPostInitCtx getauxvalAtom encodeAuxvPairs)
open VerifiedLibraries.Mallocng (MallocngCodeRodataCtx MallocngLibcAuxvCtx)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (
  aarch64_cas4_acqAtom aarch64_swp4_relAtom
  aarch64_cas4_acq_sym_ok aarch64_swp4_rel_sym_ok
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  LibsignalCliCoreLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookChunk3 PanicHookChunk4)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (transparentAuxvEntries)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (cliInputs0)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliCallocStack cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded
  cliStartupPlacement_of_full libsignalCliStaticLoaded_to_nonProtocol nonProtocol_to_noMlKem
  noMlKem_to_core noMlKem_to_cryptoSym noMlKem_to_panicHook noMlKem_to_runtime noMlKem_to_spqrFull
  cli_memcpy_uninit_of_nonProtocolNoMlKem cli_memset_uninit_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrCallocUninit (
  cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Crypto.SymBundle (CryptoSymLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesInitInnerSym
  hwcapCalleeSpec featuresAesInitInnerHwSpec features_aes_init_inner_sym_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSym AesCbcHwCtx aes256CbcEncryptSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEnc (aes_256_cbc_encrypt_uninit_atom_ok)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuCodeCtx SpqrCpuInitDeps hwcapCallSpec)

/-! ## 1. `ErrnoOwn`-Free `getauxval(AT_HWCAP)` Loop & Symbol Contract -/

private theorem encodeAuxvPairs_len (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, AtomSep.length_leBytes64, List.length_cons, ih]
    omega

private theorem reaches_mono_ret_post_auxv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs}
    {post post' : MachineRegs → SepProp}
    (hpost : ∀ rb', post' rb' ⊢ post rb')
    (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 32 ∗ post' rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 32 ∗ post rb') := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) h
  refine sepExists_elim fun rb' => Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))) ?_
  exact sepExists_intro
    (fun y => ⌜CalleeSavedPreserved rb y⌝ ∗ regsOwn y ∗ StackBelow rb.sp 32 ∗ post y) rb'

private theorem getauxval_found_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (_hsp : rb.sp.toNat % 16 = 0) (_hsp_bound : 32 ≤ rb.sp.toNat)
    (tag hwval : BitVec 64) (htag_nz : tag ≠ 0#64)
    (pre suf : List (BitVec 64 × BitVec 64))
    (curPtr x19Init : BitVec 64) (psInit : PState) (R : SepProp)
    (hpre_ne : ∀ p ∈ pre, p.1 ≠ 0#64 ∧ p.1 ≠ tag)
    (hbnd : curPtr.toNat + ((pre ++ (tag, hwval) :: suf).length + 1) * 16 ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr getauxvalAtom.id + 0x1c#64)
      (CodeAtomLoaded getauxvalAtom pl ∗
        regsOwn { rb with x0 := tag, x1 := curPtr, x19 := x19Init, x29 := rb.sp - 32#64,
                          sp := rb.sp - 32#64, pstate := psInit } ∗
        ptsTo curPtr .discarded (encodeAuxvPairs (pre ++ (tag, hwval) :: suf)) ∗
        ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗
        StackBelow (rb.sp - 32#64) 0 ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 32 ∗ (⌜rb'.x0 = hwval⌝ ∗ R)) := by
  induction pre generalizing curPtr x19Init psInit R with
  | nil =>
    simp only [List.nil_append] at hbnd ⊢
    have hsplit : ptsTo curPtr .discarded (encodeAuxvPairs ((tag, hwval) :: suf)) =
        (ptsTo curPtr .discarded (leBytes64 tag ++ leBytes64 hwval) ∗
          ptsTo (curPtr + 16#64) .discarded (encodeAuxvPairs suf)) := by
      change ptsTo curPtr .discarded ((leBytes64 tag ++ leBytes64 hwval) ++ encodeAuxvPairs suf) = _
      have hlen_pair : (leBytes64 tag ++ leBytes64 hwval).length = 16 := by simp
      have hlen_suf := encodeAuxvPairs_len suf
      have happ := ptsTo_append (addr := curPtr) (dq := .discarded)
        (bs1 := leBytes64 tag ++ leBytes64 hwval) (bs2 := encodeAuxvPairs suf)
        (by rw [hlen_pair, hlen_suf]; simp only [List.length_cons] at hbnd; omega)
      rwa [hlen_pair] at happ
    rw [hsplit]
    sym_steps 2
    sym_branch hcbz
    · exfalso; exact htag_nz (LawfulBEq.eq_of_beq hcbz)
    · sym_branch heq
      sym_steps
      sym_stack_free
      sym_ret
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    obtain ⟨hk_nz, hk_ne⟩ := hpre_ne (k, v) (.head _)
    have hrest_ne : ∀ p ∈ rest, p.1 ≠ 0#64 ∧ p.1 ≠ tag := fun p hp => hpre_ne p (.tail _ hp)
    simp only [List.cons_append] at hbnd ⊢
    have hsplit : ptsTo curPtr .discarded (encodeAuxvPairs ((k, v) :: (rest ++ (tag, hwval) :: suf))) =
        (ptsTo curPtr .discarded (leBytes64 k ++ leBytes64 v) ∗
          ptsTo (curPtr + 16#64) .discarded (encodeAuxvPairs (rest ++ (tag, hwval) :: suf))) := by
      change ptsTo curPtr .discarded ((leBytes64 k ++ leBytes64 v) ++
        encodeAuxvPairs (rest ++ (tag, hwval) :: suf)) = _
      have hlen_pair : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
      have hlen_tail := encodeAuxvPairs_len (rest ++ (tag, hwval) :: suf)
      have happ := ptsTo_append (addr := curPtr) (dq := .discarded)
        (bs1 := leBytes64 k ++ leBytes64 v) (bs2 := encodeAuxvPairs (rest ++ (tag, hwval) :: suf))
        (by rw [hlen_pair, hlen_tail]; simp only [List.length_cons] at hbnd; omega)
      rwa [hlen_pair] at happ
    rw [hsplit]
    sym_steps 2
    sym_branch hcbz
    · exfalso; exact hk_nz (LawfulBEq.eq_of_beq hcbz)
    · sym_branch heq
      · exfalso; exact hk_ne (LawfulBEq.eq_of_beq heq)
      · sym_steps
        have hbnd_rest : (curPtr + 16#64).toNat + ((rest ++ (tag, hwval) :: suf).length + 1) * 16 ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbnd
          have hcur16 : (curPtr + 16#64).toNat = curPtr.toNat + 16 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : (16 : Nat) % 2 ^ 64 = 16 := by decide
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
        norm_regs
        refine reaches_mono_ret_post_auxv
          (post' := fun rb' => ⌜rb'.x0 = hwval⌝ ∗
            (ptsTo curPtr .discarded (leBytes64 k ++ leBytes64 v) ∗ R))
          (fun _ => by sep_frame) ?_
        refine Reaches.mono_pre ?_
          (ih (curPtr + 16#64) k (subPState k tag)
            (ptsTo curPtr .discarded (leBytes64 k ++ leBytes64 v) ∗ R) hrest_ne hbnd_rest)
        sep_perm

private def getauxvalFoundHwcapSpec (hwval : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = 16#64⌝
  post := fun _ rb' => ⌜rb'.x0 = hwval⌝

private theorem getauxval_found_hwcap_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {auxvPtr hwval : BitVec 64} {pre suf : List (BitVec 64 × BitVec 64)}
    (hsym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded getauxvalAtom pl)
    (hlibc : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs (pre ++ (16#64, hwval) :: suf)))
    (hpre_ne : ∀ p ∈ pre, p.1 ≠ 0#64 ∧ p.1 ≠ 16#64)
    (hbnd : auxvPtr.toNat + ((pre ++ (16#64, hwval) :: suf).length + 1) * 16 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.symAddr "getauxval") ctx (getauxvalFoundHwcapSpec hwval) := by
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [getauxvalFoundHwcapSpec]
  have hpure : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ ⌜rb.x0 = 16#64⌝) ⊢
      ⌜rb.x0 = 16#64⌝ ∗
      (CodeAtomLoaded getauxvalAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsTo (pl.symAddr "__libc" + 8#64) .discarded (leBytes64 auxvPtr) ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs (pre ++ (16#64, hwval) :: suf))) := by
    have hdup : ctx ⊢ CodeAtomLoaded getauxvalAtom pl ∗
        (ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
          ptsTo auxvPtr .discarded (encodeAuxvPairs (pre ++ (16#64, hwval) :: suf))) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono hcode (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hlibc hauxv)))
    dsimp only [ptsToU64] at hdup
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    sep_perm
  refine Reaches.mono_pre hpure (Reaches.pure_left fun hx0 => ?_)
  have hrb0 : rb = { rb with x0 := 16#64 } := by rw [AtomSep.MachineRegs.eta_eq rb, hx0]
  rw [hrb0]
  sym_stack_alloc 32
  sym_steps 4
  sym_branch heq23
  sym_steps 2
  norm_regs
  refine reaches_mono_ret_post_auxv
    (post' := fun rb' => ⌜rb'.x0 = hwval⌝ ∗
      ptsTo (pl.symAddr "__libc" + 8#64) .discarded (leBytes64 auxvPtr))
    (fun _ => by sep_frame) ?_
  refine Reaches.mono_pre ?_
    (getauxval_found_loop { rb with x0 := 16#64 } hsp hsp_bound 16#64 hwval (by decide)
      pre suf auxvPtr rb.x19 (subPState 16#64 23#64)
      (ptsTo (pl.symAddr "__libc" + 8#64) .discarded (leBytes64 auxvPtr)) hpre_ne hbnd)
  sep_perm

private theorem transparentAuxv_cliInputs0_split (i : Inputs) (phdrAddr : BitVec 64)
    (phnum : Nat) (entryAddr : BitVec 64) :
    ∃ pre suf,
      transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr =
        pre ++ (16#64, 0x2319fb#64) :: suf ∧
      ∀ p ∈ pre, p.1 ≠ 0#64 ∧ p.1 ≠ 16#64 := by
  let inp := cliInputs0 i
  refine ⟨[ (Arm64.Process.AuxvTag.phdr, phdrAddr)
          , (Arm64.Process.AuxvTag.phent, BitVec.ofNat 64 56)
          , (Arm64.Process.AuxvTag.phnum, BitVec.ofNat 64 phnum)
          , (Arm64.Process.AuxvTag.pagesz, BitVec.ofNat 64 Obj.pageSize)
          , (Arm64.Process.AuxvTag.base, 0#64)
          , (Arm64.Process.AuxvTag.flags, 0#64)
          , (Arm64.Process.AuxvTag.entry, entryAddr)
          , (Arm64.Process.AuxvTag.uid, inp.init.auxv.uid)
          , (Arm64.Process.AuxvTag.euid, inp.init.auxv.euid)
          , (Arm64.Process.AuxvTag.gid, inp.init.auxv.gid)
          , (Arm64.Process.AuxvTag.egid, inp.init.auxv.egid)
          , (Arm64.Process.AuxvTag.platform,
              LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentPlatformAddr inp) ],
          [ (Arm64.Process.AuxvTag.clktck, 100#64)
          , (Arm64.Process.AuxvTag.secure, inp.init.auxv.secure)
          , (Arm64.Process.AuxvTag.random,
              LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr inp)
          , (Arm64.Process.AuxvTag.hwcap2, inp.init.auxv.hwcap2)
          , (Arm64.Process.AuxvTag.execfn,
              LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentExecfnAddr inp) ],
          rfl, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only; decide)

/-! ## 2. Public `getauxval_hwcap`, `SpqrCpuInitDeps`, & Hardware AES-256-CBC Contracts -/

/-- Polymorphic `ErrnoOwn`-free `getauxval_hwcap()` contract (`hwcapCallSpec 0x2319fb#64 32 emp emp`)
for any `onExit` and `ctx` entailing `CliNonProtocolNoMlKemLoaded` and `MallocngLibcAuxvCtx`. -/
theorem cli_getauxval_hwcap_auxv_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) := by
  obtain ⟨pre, suf, hpairs_eq, hpre_ne⟩ := transparentAuxv_cliInputs0_split i phdrAddr phnum entryAddr
  have hcore := noMlKem_to_core hstat
  have hcode_ga : ctx ⊢ CodeAtomLoaded getauxvalAtom pl :=
    Entails.trans hcore (by dsimp only [LibsignalCliCoreNoMlKemNoMainLoaded]; sep_frame)
  have hsym_ctx := noMlKem_to_cryptoSym hstat
  have hcode_hw : ctx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl :=
    Entails.trans hsym_ctx (by dsimp only [CryptoSymLoadedCtx, LibsignalBinary.Proofs.Crypto.Aes.Base.AesLoadedCtx]; sep_frame)
  let auxvPtr := execveAuxvPtr sp0 (cliInputs0 i)
  have hlibc : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr :=
    Entails.trans haux_ctx (by unfold MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  have hauxv : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs (pre ++ (16#64, 0x2319fb#64) :: suf)) := by
    rw [← hpairs_eq]
    exact Entails.trans haux_ctx (by unfold MallocngLibcAuxvCtx; sep_frame)
  have hbnd_p : ctx ⊢ ⌜auxvPtr.toNat + ((pre ++ (16#64, 0x2319fb#64) :: suf).length + 1) * 16 ≤ 2 ^ 64⌝ := by
    rw [← hpairs_eq]
    refine Entails.trans haux_ctx ?_
    unfold MallocngLibcAuxvCtx
    refine pure_sepConj_elim_left fun ⟨_, _, hb, _, _⟩ => ?_
    exact Entails.trans (AtomSep.affine_elim _) (pure_intro hb)
  rw [hfull.cryptoFull.sym.aes.sym_hwcap]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [hwcapCallSpec]
  refine Reaches.assert_pure (φ := auxvPtr.toNat + ((pre ++ (16#64, 0x2319fb#64) :: suf).length + 1) * 16 ≤ 2 ^ 64)
    (Entails.trans (by sep_frame : _ ⊢ ctx) hbnd_p) fun hbnd => ?_
  have hga := getauxval_found_hwcap_sym_ok (onExit := onExit) hfull.extra.sym_getauxval
    hcode_ga hlibc hauxv hpre_ne hbnd
  sym_step
  change Reaches onExit _ (ctx ∗ regsOwn { rb0 with x0 := 16#64 } ∗ StackBelow rb0.sp 32) _
  have htarget :
      pl.callTarget rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id
        0x04 (.sym "getauxval" false) = pl.symAddr "getauxval" := by
    simp [LinkPlacement.callTarget, hfull.cryptoFull.sym.aes.ven_hwcap_getauxval, LinkPlacement.targetBase]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb0 with x0 := 16#64 } ∗ StackBelow ({ rb0 with x0 := 16#64 } : MachineRegs).sp 32 ∗
      (getauxvalFoundHwcapSpec 0x2319fb#64).pre { rb0 with x0 := 16#64 } ∗ emp)
    (by dsimp only [getauxvalFoundHwcapSpec]; sep_frame) ?_
  refine step_atom_tail_jump26_conseq
    (atom := rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom)
    (off := 0x04) (r := { offset := 0x04, kind := .jump26, target := .sym "getauxval" false, addend := 0 })
    (rb0 := rb0) (rb := { rb0 with x0 := 16#64 }) (cap := 32)
    (spec := getauxvalFoundHwcapSpec 0x2319fb#64) (R := emp)
    hcode_hw (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl {}
    hsp (Nat.le_refl 32) (by rw [htarget]; exact hga) ?_
  intro rb' _hcs
  dsimp only [getauxvalFoundHwcapSpec]; sep_perm

/-- Polymorphic `ErrnoOwn`-free `getauxval_hwcap()` contract (`hwcapCallSpec 0x2319fb#64 32 emp emp`)
for any `onExit` and `ctx` entailing `CliNonProtocolLoaded` and `MallocngLibcAuxvCtx`. -/
theorem cli_getauxval_hwcap_auxv_of_nonProtocol {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_auxv_of_nonProtocolNoMlKem hfull i sp0 (nonProtocol_to_noMlKem hstat) haux_ctx

/-- Polymorphic `ErrnoOwn`-free `getauxval_hwcap()` contract (`hwcapCallSpec 0x2319fb#64 32 emp emp`)
for any `onExit` and `ctx` entailing `LibsignalCliStaticLoaded` and `MallocngLibcAuxvCtx`. -/
theorem cli_getauxval_hwcap_auxv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_auxv_of_nonProtocol hfull i sp0
    (libsignalCliStaticLoaded_to_nonProtocol hstat) haux_ctx

/-- `hwcapCalleeSpec` variant of `cli_getauxval_hwcap_auxv_of_nonProtocolNoMlKem`. -/
theorem cli_getauxval_hwcap_callee_auxv_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  AbiCallOk.conseq (Nat.le_refl 32)
    (fun _ => by dsimp only [hwcapCalleeSpec, hwcapCallSpec]; sep_perm)
    (fun _ _ => by dsimp only [hwcapCalleeSpec, hwcapCallSpec]; sep_perm)
    (cli_getauxval_hwcap_auxv_of_nonProtocolNoMlKem hfull i sp0 hstat haux_ctx)

/-- `hwcapCalleeSpec` variant of `cli_getauxval_hwcap_auxv_of_nonProtocol`. -/
theorem cli_getauxval_hwcap_callee_auxv_of_nonProtocol {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_callee_auxv_of_nonProtocolNoMlKem hfull i sp0
    (nonProtocol_to_noMlKem hstat) haux_ctx

/-- `hwcapCalleeSpec` variant of `cli_getauxval_hwcap_auxv_ok` (`AT_HWCAP = 0x2319fb#64`). -/
theorem cli_getauxval_hwcap_callee_auxv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (haux_ctx : ctx ⊢ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_callee_auxv_of_nonProtocol hfull i sp0
    (libsignalCliStaticLoaded_to_nonProtocol hstat) haux_ctx

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_getauxval_hwcap_emp_ok`. -/
theorem cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) := by
  have hctxM : ctx ⊢ MallocngCodeRodataCtx pl _ (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes 0#8 := hm
  exact cli_getauxval_hwcap_auxv_of_nonProtocolNoMlKem hfull i sp0 hstat
    (Entails.trans hctxM (by unfold MallocngCodeRodataCtx; sep_frame))

/-- `CliNonProtocolLoaded` variant of `cli_getauxval_hwcap_emp_ok`. -/
theorem cli_getauxval_hwcap_emp_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hm

/-- `ErrnoOwn`-free `getauxval_hwcap()` contract (`hwcapCallSpec 0x2319fb#64 32 emp emp`). -/
theorem cli_getauxval_hwcap_emp_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCallSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_emp_of_nonProtocol hfull i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hm

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_getauxval_hwcap_callee_emp_ok`. -/
theorem cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  AbiCallOk.conseq (Nat.le_refl 32)
    (fun _ => by dsimp only [hwcapCalleeSpec, hwcapCallSpec]; sep_perm)
    (fun _ _ => by dsimp only [hwcapCalleeSpec, hwcapCallSpec]; sep_perm)
    (cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)

/-- `CliNonProtocolLoaded` variant of `cli_getauxval_hwcap_callee_emp_ok`. -/
theorem cli_getauxval_hwcap_callee_emp_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem hfull i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm

/-- `hwcapCalleeSpec` variant of `cli_getauxval_hwcap_emp_ok` (`AT_HWCAP = 0x2319fb#64`). -/
theorem cli_getauxval_hwcap_callee_emp_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec 0x2319fb#64 32 emp emp) :=
  cli_getauxval_hwcap_callee_emp_of_nonProtocol hfull i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hm

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_spqrCpuInitDeps`. -/
theorem cli_spqrCpuInitDeps_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    SpqrCpuInitDeps onExit pl ctx (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
      0x2319fb#64 32 emp emp := by
  have hph := noMlKem_to_panicHook hstat
  have honce : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hph (by dsimp only [PanicHookLoadedCtx, PanicHookChunk3]; sep_frame)
  have hcas_c : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hph (by dsimp only [PanicHookLoadedCtx, PanicHookChunk4]; sep_frame)
  have hswp_c : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hph (by dsimp only [PanicHookLoadedCtx, PanicHookChunk4]; sep_frame)
  have hcpu_c : ctx ⊢ SpqrCpuCodeCtx pl :=
    Entails.trans (noMlKem_to_spqrFull hstat)
      (by dsimp only [SpqrFullLoadedCtx, PolyLoadedCtx]; extract_loaded_ctx)
  refine {
    storage_align := hfull.spqrFull.gf16.storage_align
    sym_once := hfull.spqrFull.sym_once_call
    code_once := honce
    code_cpu := hcpu_c
    ven_cas1 := hfull.spqrFull.ven_once_cas1
    ven_cas2 := hfull.spqrFull.ven_once_cas2
    ven_swp := hfull.spqrFull.ven_once_swp
    ven_init := hfull.spqrFull.ven_cpu_init
    cas_ok := fun rb cap hsp hcap =>
      Reaches.mono_pre (sepConj_mono hcas_c Entails.rfl)
        (aarch64_cas4_acq_sym_ok dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE
          hfull.extra.sym_cas4_acq rb cap hsp hcap)
    swp_ok := fun rb cap hsp hcap =>
      Reaches.mono_pre (sepConj_mono hswp_c Entails.rfl)
        (aarch64_swp4_rel_sym_ok dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING
          hfull.extra.sym_swp4_rel rb cap hsp hcap)
    hwcap_ok := cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
  }

/-- `CliNonProtocolLoaded` variant of `cli_spqrCpuInitDeps`. -/
theorem cli_spqrCpuInitDeps_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    SpqrCpuInitDeps onExit pl ctx (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
      0x2319fb#64 32 emp emp :=
  cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ dqLse lseFlag
    (nonProtocol_to_noMlKem hstat) hm

/-- Assembles `SpqrCpuInitDeps` (`AT_HWCAP = 0x2319fb#64`, `emp` pre/post) for SPQR GF16/Poly calls. -/
theorem cli_spqrCpuInitDeps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    SpqrCpuInitDeps onExit pl ctx (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
      0x2319fb#64 32 emp emp :=
  cli_spqrCpuInitDeps_of_nonProtocol hfull i Q sp0 γ dqLse lseFlag
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hm

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_features_aes_init_inner_hw_ok`. -/
theorem cli_features_aes_init_inner_hw_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (oldVal : BitVec 8) :
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl oldVal) := by
  have hsym_ctx := noMlKem_to_cryptoSym hstat
  have hcode_init : ctx ⊢ CodeAtomLoaded
      rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl :=
    Entails.trans hsym_ctx (by dsimp only [CryptoSymLoadedCtx, AesCbcHwCtx]; sep_frame)
  have hhw_emp := cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
  have hhw_errno : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec 0x2319fb#64 32 ErrnoOwn ErrnoOwn) := by
    intro rb cap hsp hcap
    dsimp only [hwcapCalleeSpec]
    refine Reaches.mono_pre
      (P' := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ emp) ∗ ErrnoOwn)
      (by sep_perm)
      (Reaches.mono_post ?_ (Reaches.frame ErrnoOwn (hhw_emp rb cap hsp hcap)))
    intro pc'
    dsimp only [hwcapCallSpec]
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
    simp only [AtomSep.sepConj_emp]
    exact Entails.of_eq (by sep_perm)
  exact features_aes_init_inner_sym_ok oldVal 0x2319fb#64 32 ErrnoOwn ErrnoOwn
    hfull.cryptoFull.sym.aesCbc.sym_features_aes_init_inner hcode_init
    hfull.cryptoFull.sym.aesCbc.ven_init_inner hhw_errno

/-- `CliNonProtocolLoaded` variant of `cli_features_aes_init_inner_hw_ok`. -/
theorem cli_features_aes_init_inner_hw_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (oldVal : BitVec 8) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl oldVal) :=
  cli_features_aes_init_inner_hw_of_nonProtocolNoMlKem hfull i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm oldVal

/-- Hardware-enabled (`AT_HWCAP = 0x2319fb#64`) `features_aes::init_get::init_inner` contract. -/
theorem cli_features_aes_init_inner_hw_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (oldVal : BitVec 8) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl oldVal) :=
  cli_features_aes_init_inner_hw_of_nonProtocol hfull i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hm oldVal

/-- `onExit`-polymorphic `CliNonProtocolNoMlKemLoaded` variant of `cli_aes256_cbc_encrypt_ok`. -/
theorem cli_aes256_cbc_encrypt_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa m.mallocStackNeed cliSpqrSendBudgets.aesInitStack) := by
  intro m
  have hsym_ctx := noMlKem_to_cryptoSym hstat
  have hc_cbc : ctx ⊢ AesCbcHwCtx pl :=
    Entails.trans hsym_ctx (by dsimp only [CryptoSymLoadedCtx]; sep_frame)
  have hbase : AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa cliCallocStack 48) := by
    rw [hfull.cryptoFull.sym.aesCbc.sym_aes_cbc_encrypt]
    exact aes_256_cbc_encrypt_uninit_atom_ok hfull.cryptoFull.sym.aesCbc hc_cbc
      m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
      sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes pa sa cliCallocStack
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat)
      (cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat)
      (hrt.rust_no_alloc_shim_ok (onExit := onExit) (noMlKem_to_runtime hstat))
      (cli_rust_alloc_zeroed_uninit_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm pa sa)
      (cli_features_aes_init_inner_hw_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm 0xff#8)
  intro rb cap hsp hcap
  have hneed_le :
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa cliCallocStack 48).stackNeed ≤
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa m.mallocStackNeed cliSpqrSendBudgets.aesInitStack).stackNeed := by
    dsimp only [aes256CbcEncryptSpec, cliCallocStack, cliSpqrSendBudgets]
    exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (by decide : Nat.max 32768 48 ≤ 131072)
        (Nat.le_trans (Nat.le_max_right m.mallocStackNeed 131072) (Nat.le_max_right 256 _))⟩) 4336
  exact hbase rb cap hsp (Nat.le_trans hneed_le hcap)

/-- `CliNonProtocolLoaded` variant of `cli_aes256_cbc_encrypt_ok`. -/
theorem cli_aes256_cbc_encrypt_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa m.mallocStackNeed cliSpqrSendBudgets.aesInitStack) :=
  cli_aes256_cbc_encrypt_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes pa sa

/-- Full-range (`MAX_MALLOC_REQ`) stripped-safe hardware AES-256-CBC-PKCS#7 encryption contract
matching `CliSpqrSendExtDeps.aes256_cbc_encrypt_ok`. -/
theorem cli_aes256_cbc_encrypt_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa m.mallocStackNeed cliSpqrSendBudgets.aesInitStack) :=
  cli_aes256_cbc_encrypt_of_nonProtocol hfull hrt i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hm
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes pa sa

end LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
