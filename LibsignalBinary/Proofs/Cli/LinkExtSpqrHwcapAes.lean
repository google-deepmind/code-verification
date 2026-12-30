/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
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
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp
import LibsignalBinary.Proofs.Common.V4ShallowCompat
import GeneratedLean.VDec.CryptoV5AesCpuFeat1Decomp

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
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left)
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
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2
  cliMkMallocngGib2OnExit_ctx_to_cpuCrypto)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliCpuCryptoCtx cliInputs0)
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

private theorem encodeAuxvPairs_drop_16 (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i ≤ pairs.length) :
    (encodeAuxvPairs pairs).drop (16 * i) = encodeAuxvPairs (pairs.drop i) := by
  induction pairs generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    cases i with
    | zero => simp
    | succ j =>
      have hj : j ≤ rest.length := by simpa using hi
      have hlen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
      have h16 : 16 * (j + 1) = 16 + 16 * j := by omega
      change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest).drop (16 * (j + 1)) =
        encodeAuxvPairs (rest.drop j)
      rw [h16, List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; omega),
        List.nil_append, hlen, Nat.add_sub_cancel_left]
      exact ih j hj

private theorem encodeAuxvPairs_slice_tag (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i)).take 8 = leBytes64 (pairs[i]'hi).1 := by
  rw [encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).take 8 =
    leBytes64 k
  rw [List.append_assoc]
  exact List.take_left' (AtomSep.Pure.leBytes64_length k)

private theorem encodeAuxvPairs_slice_val (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i + 8)).take 8 = leBytes64 (pairs[i]'hi).2 := by
  rw [← List.drop_drop, encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change (((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).drop 8).take 8 =
    leBytes64 v
  rw [List.append_assoc, List.drop_append_of_le_length (by simp),
    List.drop_eq_nil_of_le (by simp), List.nil_append]
  exact List.take_left' (AtomSep.Pure.leBytes64_length v)

private def getauxvalFoundHwcapSpec (hwval : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb => ⌜rb.x0 = 16#64⌝
  post := fun _ rb' => ⌜rb'.x0 = hwval⌝

private def getauxvalFoundMemSpec (pl : LinkPlacement) (auxvPtr hwval : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = 16#64⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)
  post := fun _ rb' =>
    ⌜rb'.x0 = hwval⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)

private def getauxvalFoundEnvCtx (pl : LinkPlacement) : ProofLib.Arm64.V4.Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.symAddr "__libc" else 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private def getauxvalFoundV4Spec (pl : LinkPlacement) (auxvPtr hwval : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) : ProofLib.V4.V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 tag] =>
      ⌜tag = 16#64⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 hwval]⌝ ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)

private def getauxvalFoundMem (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) : ProofLib.V4.Shallow.MemState :=
  LibsignalBinary.Proofs.Common.V4ShallowCompat.memState2
    ⟨.immut .discarded, ⟨pl.symAddr "__libc" + 8#64, 8⟩⟩ (leBytes64 auxvPtr)
    ⟨.immut .discarded, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩ (encodeAuxvPairs pairs)

private theorem getauxvalFoundMem_wellSized (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) :
    (getauxvalFoundMem pl auxvPtr pairs).WellSized := by
  refine LibsignalBinary.Proofs.Common.V4ShallowCompat.memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact AtomSep.Pure.leBytes64_length auxvPtr
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | _ + 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

private theorem getauxvalFoundMem_interp (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) :
    ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
        (getauxvalFoundMem pl auxvPtr pairs) =
      (ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) := by
  change (ptsTo (pl.symAddr "__libc" + 8#64) .discarded (leBytes64 auxvPtr) ∗
    (ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗ emp)) = _
  rw [AtomSep.sepConj_emp]; rfl

private theorem getauxval_found_hwcap_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {auxvPtr hwval : BitVec 64} {pre suf : List (BitVec 64 × BitVec 64)}
    (hsym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id)
    (hven : pl.veneerAt getauxvalAtom.id 0x48 = none)
    (hcode : ctx ⊢ CodeAtomLoaded getauxvalAtom pl)
    (hlibc : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs (pre ++ (16#64, hwval) :: suf)))
    (hpre_ne : ∀ p ∈ pre, p.1 ≠ 0#64 ∧ p.1 ≠ 16#64)
    (hbnd : auxvPtr.toNat + ((pre ++ (16#64, hwval) :: suf).length + 1) * 16 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.symAddr "getauxval") ctx (getauxvalFoundHwcapSpec hwval) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  open LibsignalBinary.Proofs.Common.V4ShallowCompat (
    shallowStateOfSep shallow_interpWorld_sep
    abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas
    wpOps_cons_load_world_off_erased regionLiftTerm_loop_erased
  ) in
  open VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp (
    getauxval_cc getauxval_hints getauxval_l2 getauxval_lowerSound
  ) in
  let pairs := pre ++ (16#64, hwval) :: suf
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getauxvalAtom pl := by
    refine Entails.trans (AtomSep.affine_elim _) ?_
    refine AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have h48 : r.offset = 0x48 := by
      have hall : ∀ r ∈ getauxvalAtom.relocs,
          (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x48 := by decide
      exact hall r hr hkind
    rw [h48]; exact hven
  have hLower := getauxval_lowerSound onExit pl ctx (getauxvalFoundEnvCtx pl) hcode hVen
    (fun _ _ _ _ _ _ _ hcall => False.elim hcall)
    (fun desc hdesc => by
      simp only [getauxval_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
      rcases hdesc with rfl | rfl <;>
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
          getauxvalFoundEnvCtx])
  have hAlloc : getauxval_l2.allocas = [] := by
    rw [getauxval_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  have hMemSpec : AbiCallOk onExit (pl.atomAddr getauxvalAtom.id) ctx
      (getauxvalFoundMemSpec pl auxvPtr hwval pairs) := by
    refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas
      (stSpec := shallowStateOfSep)
      (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] })
      (pre := fun args w =>
        args = [.int .w64 16#64] ∧
        (pl.symAddr "__libc" + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
        w = { mem := getauxvalFoundMem pl auxvPtr pairs, user := emp })
      (exitPost := fun _ _ _ => False)
      (v4Spec := getauxvalFoundV4Spec pl auxvPtr hwval pairs)
      hAlloc (Nat.le_refl 32)
      (fun _ => Entails.rfl)
      (fun _ rb' => by
        dsimp only [getauxvalFoundV4Spec, getauxvalFoundMemSpec, readCallConvRets,
          getauxval_cc, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun hret => ?_
        have hx0 : rb'.x0 = hwval := by
          have h := List.cons.inj hret
          exact Val.int.inj h.1 |>.2 |> eq_of_heq
        exact pure_sepConj_intro_left hx0 Entails.rfl)
      hLower
      (fun args => by
        dsimp only [getauxvalFoundV4Spec]
        cases args with
        | nil => exact AtomSep.pure_elim False.elim
        | cons a rest =>
          cases a with
          | int w tag =>
            cases w with
            | w64 =>
              cases rest with
              | nil =>
                dsimp only [ptsToU64]
                refine pure_sepConj_elim_left fun htag => ?_; subst htag
                refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _)) ?_
                refine Entails.trans (by sep_perm : _ ⊢
                  ⌜(pl.symAddr "__libc" + 8#64).toNat + (leBytes64 auxvPtr).length ≤ 2 ^ 64⌝ ∗ _) ?_
                refine pure_sepConj_elim_left fun hNwLibc => ?_
                let w0 : WorldState SepProp := { mem := getauxvalFoundMem pl auxvPtr pairs, user := emp }
                refine Entails.trans ?_ (sepExists_intro _ w0)
                refine pure_sepConj_intro_left ⟨rfl, by simpa using hNwLibc, rfl⟩ ?_
                rw [shallow_interpWorld_sep]; dsimp only [w0]; rw [getauxvalFoundMem_interp]
                dsimp only [ptsToU64]; sep_perm
              | cons _ _ => exact AtomSep.pure_elim False.elim
            | _ => exact AtomSep.pure_elim False.elim
          | _ => exact AtomSep.pure_elim False.elim)
      (fun args ab w0 ⟨hargs, hNwLibc, hw0⟩ => by
        subst hargs hw0
        have hbnd' : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := hbnd
        let w0 : WorldState SepProp := { mem := getauxvalFoundMem pl auxvPtr pairs, user := emp }
        have hWs0 : w0.mem.WellSized := getauxvalFoundMem_wellSized pl auxvPtr pairs
        have hLenAuxv : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 :=
          encodeAuxvPairs_len pairs
        have hNwAuxv : (Extent.mk auxvPtr (encodeAuxvPairs pairs).length).NoWrap := by
          rw [Extent.NoWrap, hLenAuxv]; exact hbnd
        have hPairsLen : pre.length < pairs.length := by
          dsimp only [pairs]; simp only [List.length_append, List.length_cons]; omega
        let loopInv : List Val → WorldState SepProp → Prop := fun bArgs w =>
          w = w0 ∧ ∃ idx : Nat, idx ≤ pre.length ∧
            bArgs = [.int .w64 16#64, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * idx))]
        let loopMeas : List Val → WorldState SepProp → Nat := fun bArgs _ =>
          match bArgs with
          | [_, .int .w64 cur] => pre.length - ((cur - auxvPtr).toNat / 16)
          | _ => 0
        have hLoop : RegionLiftTerm arm64V4Arch .erased (getauxvalFoundEnvCtx pl) { tlsBase := 0#64 }
            getauxval_l2 ab
            ((getauxvalFoundV4Spec pl auxvPtr hwval pairs).post [.int .w64 16#64])
            ((getauxvalFoundV4Spec pl auxvPtr hwval pairs).post [.int .w64 16#64])
            (fun out _ => onExit out) shallowStateOfSep
            { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8], exits := [] }
            loopInv (fun _ _ _ => False) := by
          refine regionLiftTerm_loop_erased (rv := { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8], exits := [] })
            loopInv loopMeas (fun _ _ _ => False) rfl fun m bArgs w F hInv hMeas hExit => ?_
          rcases hInv with ⟨rfl, idx, hIdxLe, rfl⟩
          have hIdxLt : idx < pairs.length := Nat.lt_of_le_of_lt hIdxLe hPairsLen
          have hMeasEq : pre.length - idx = m := by
            dsimp only [loopMeas] at hMeas
            have hSub : ((auxvPtr + BitVec.ofNat 64 (16 * idx)) - auxvPtr).toNat = 16 * idx := by
              have hEq : (auxvPtr + BitVec.ofNat 64 (16 * idx)) - auxvPtr = BitVec.ofNat 64 (16 * idx) := by
                bv_omega
              rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hSub, Nat.mul_div_right idx (by decide)] at hMeas
            exact hMeas
          have hLoadKey :
              w0.mem.loadVal .w64 ⟨1, 16 * idx, 8⟩ = .int .w64 (pairs[idx]'hIdxLt).1 := by
            change Val.decodeLE .w64 (((encodeAuxvPairs pairs).drop (16 * idx)).take 8) = _
            rw [encodeAuxvPairs_slice_tag pairs idx hIdxLt, val_decodeLE_w64]
          refine wpOps_cons_load_world_off_erased
            (oid := 1) (o := ⟨.immut .discarded, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩)
            (off := 16 * idx)
            rfl hNwAuxv hWs0 rfl (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
          rw [hLoadKey]
          by_cases hFound : idx = pre.length
          · subst hFound
            have hPairEq : pairs[pre.length]'hIdxLt = (16#64, hwval) := by
              dsimp only [pairs]; simp
            rw [hPairEq]; dsimp only
            wp_erased_steps
            wp_erased_split hk0
            · cases hk0
            · wp_erased_enter_l2; wp_erased_steps
              wp_erased_split hMatch
              · wp_erased_enter_l2; wp_erased_pure
                have hLoadVal :
                    w0.mem.loadVal .w64 ⟨1, 16 * pre.length + 8, 8⟩ = .int .w64 hwval := by
                  change Val.decodeLE .w64 (((encodeAuxvPairs pairs).drop (16 * pre.length + 8)).take 8) = _
                  rw [encodeAuxvPairs_slice_val pairs pre.length hIdxLt, hPairEq, val_decodeLE_w64]
                have hAddrVal :
                    (auxvPtr + BitVec.ofNat 64 (16 * pre.length)) + 8#64 =
                      auxvPtr + BitVec.ofNat 64 (16 * pre.length + 8) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                refine wpOps_cons_load_world_off_erased
                  (oid := 1) (o := ⟨.immut .discarded, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩)
                  (off := 16 * pre.length + 8)
                  rfl hNwAuxv hWs0 hAddrVal (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
                rw [hLoadVal]; wp_erased_term
                wp_erased_enter_l2; wp_erased_steps
                rw [BitVec.zero_or]
                dsimp only [getauxvalFoundV4Spec, Shallow.interpWorld, shallowStateOfSep, w0]
                rw [getauxvalFoundMem_interp]
                refine pure_sepConj_intro_left rfl ?_
                change ((ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
                  ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)) ∗ emp) ∗ F ⊢ _
                sep_cancel
              · cases hMatch
          · have hIdxPre : idx < pre.length := Nat.lt_of_le_of_ne hIdxLe hFound
            have hPairEq : pairs[idx]'hIdxLt = pre[idx]'hIdxPre := by
              dsimp only [pairs]; exact List.getElem_append_left hIdxPre
            obtain ⟨hkNz, hkNe⟩ := hpre_ne (pre[idx]'hIdxPre) (List.getElem_mem hIdxPre)
            rw [hPairEq]
            wp_erased_steps
            wp_erased_split hk0
            · exact False.elim (hkNz (LawfulBEq.eq_of_beq hk0))
            · wp_erased_enter_l2; wp_erased_steps
              wp_erased_split hMatch
              · exact False.elim (hkNe (LawfulBEq.eq_of_beq hMatch))
              · wp_erased_enter_l2; wp_erased_steps
                have hNextPtr :
                    (auxvPtr + BitVec.ofNat 64 (16 * idx)) + 16#64 =
                      auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)) := by
                  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
                  rw [BitVec.add_assoc, h16, ← BitVec.ofNat_add]
                  exact congrArg (auxvPtr + BitVec.ofNat 64 ·) (by omega)
                rw [hNextPtr]
                have hNextMeas :
                    loopMeas [.int .w64 16#64, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)))] w0 < m := by
                  dsimp only [loopMeas]
                  have hSub : ((auxvPtr + BitVec.ofNat 64 (16 * (idx + 1))) - auxvPtr).toNat =
                      16 * (idx + 1) := by
                    have hEq : (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1))) - auxvPtr =
                        BitVec.ofNat 64 (16 * (idx + 1)) := by bv_omega
                    rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rw [hSub, Nat.mul_div_right (idx + 1) (by decide)]; omega
                exact hExit 2 [.int .w64 16#64, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)))] w0
                  (by simp) (Or.inl ⟨rfl, ⟨rfl, idx + 1, hIdxPre, rfl⟩, hNextMeas⟩)
        refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hArgs, hW⟩ _ => ?_
        subst hArgs hW
        wp_erased_steps
        wp_erased_split heq23
        · cases heq23
        · wp_erased_enter_l2; wp_erased_pure
          have hLibc8 :
              (((getauxvalFoundEnvCtx pl).symAddr 0 + BitVec.ofInt 64 8) &&& 0xfffffffffffff000#64) +
                (((getauxvalFoundEnvCtx pl).symAddr 0 + BitVec.ofInt 64 8) &&& 0x0000000000000fff#64) =
                pl.symAddr "__libc" + 8#64 :=
            AtomSep.Pure.pageOf_add_lo12Of (pl.symAddr "__libc" + 8#64)
          have hLoadAuxv : w0.mem.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 auxvPtr := by
            change Val.decodeLE .w64 (((leBytes64 auxvPtr).drop 0).take 8) = _
            rw [List.drop_zero, List.take_of_length_le (by simp), val_decodeLE_w64]
          refine wpOps_cons_load_world_off_erased
            (oid := 0) (o := ⟨.immut .discarded, ⟨pl.symAddr "__libc" + 8#64, 8⟩⟩) (off := 0)
            rfl (by simpa [Extent.NoWrap] using hNwLibc) hWs0
            (by simpa [envGet, Val.as64, BitVec.add_zero, arm64V4Arch] using hLibc8)
            (by dsimp only [MemW.bytes]; omega) ?_
          rw [hLoadAuxv]; wp_erased_term
          have hZeroPtr : auxvPtr = auxvPtr + BitVec.ofNat 64 (16 * 0) := by simp
          exact hLoop [.int .w64 16#64, .int .w64 auxvPtr] w0 F
            ⟨rfl, 0, Nat.zero_le _, by rw [← hZeroPtr]⟩
            (fun _ _ _ _ h => False.elim h))
      rfl (fun _ _ _ _ h => h)
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hdup : ctx ⊢ ctx ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hlibc hauxv)))
  refine Reaches.conseq ?_ (fun _ => ?_) (hMemSpec rb 32 hsp (Nat.le_refl 32))
  · dsimp only [getauxvalFoundHwcapSpec, getauxvalFoundMemSpec]
    exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)
  · dsimp only [getauxvalFoundHwcapSpec, getauxvalFoundMemSpec]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by sep_cancel))))

private theorem getauxval_hwcap_found_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwval : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl)
    (hven : pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") ctx (getauxvalFoundHwcapSpec hwval)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id)
      ctx (hwcapCallSpec hwval 32 emp emp) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.CryptoV5AesCpuFeat1Decomp
    (cryptoAesCpuFeat1_ccTable cryptoAesCpuFeat1_hints cryptoAesCpuFeat1_l2
      cryptoAesCpuFeat1_lowerSoundWith) in
  let hwcapAtom := rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded hwcapAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) <|
      AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr _ => by
        have hoff : r.offset = 0x04 := by revert r hr; decide
        rw [hoff]; exact hven
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "getauxval"
    | _ => pl.atomAddr hwcapAtom.id
  let stackOf : SymId → Nat := fun _ => 32
  let preGetauxval : List (BitVec 64) → SepProp
    | [x0] => ⌜x0 = 16#64⌝
    | _ => ⌜False⌝
  let postGetauxval : List (BitVec 64) → List (BitVec 64) → SepProp
    | [_], [r0] => ⌜r0 = hwval⌝
    | _, _ => ⌜False⌝
  let ext := (Arm64EnvCtx.empty symAddr cryptoAesCpuFeat1_ccTable).withCall 0 1
    (mkV4GprSpec 1 1 1 preGetauxval postGetauxval)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr cryptoAesCpuFeat1_ccTable stackOf)
      rfl (Nat.le_refl 32) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hgetauxval
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := cryptoAesCpuFeat1_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl
      fun envCtx hSym _ hConvs hCalls => by
        refine arm64NoTpidr_to_with <|
          (cryptoAesCpuFeat1_lowerSoundWith
            (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
            (maxCalleeStack := 32) (calleeStack := fun _ => 32)
            (hCode := hcode) (hVen := hVen)
            (hStackLe := fun _ _ => Nat.le_refl 32) (hCalls := ?_)).forget
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [cryptoAesCpuFeat1_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext, symAddr, stackOf, hSym, hConvs,
          ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty,
          AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 0 1 calleeCc sig spec hcc hsig hcall
  let preHwcap : List (BitVec 64) → SepProp := fun _ => emp
  let postHwcap : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] => ⌜r0 = hwval⌝ ∗ emp
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0)
    (nArgs := 0) (nRets := 1) hLinked rfl (Nat.le_refl 32)
    preHwcap postHwcap (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases List.eq_nil_of_length_eq_zero hxs with rfl
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext) (xs := [16#64]) (F := emp)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
  · dsimp only [preHwcap, preGetauxval]
    exact pure_sepConj_intro_left (rfl : (16#64 : BitVec 64) = 16#64) Entails.rfl
  · intro r0; dsimp only [postGetauxval, postHwcap]; exact Entails.rfl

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
  refine Reaches.assert_pure (φ := auxvPtr.toNat + ((pre ++ (16#64, 0x2319fb#64) :: suf).length + 1) * 16 ≤ 2 ^ 64)
    (Entails.trans (by sep_frame : _ ⊢ ctx) hbnd_p) fun hbnd => ?_
  have hga := getauxval_found_hwcap_sym_ok (onExit := onExit) hfull.extra.sym_getauxval
    hfull.extra.ven_getauxval_errno hcode_ga hlibc hauxv hpre_ne hbnd
  exact getauxval_hwcap_found_atom_ok hcode_hw hfull.cryptoFull.sym.aes.ven_hwcap_getauxval hga
    rb0 32 hsp (Nat.le_refl 32)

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
  have hcpu_crypto : ctx ⊢ CliCpuCryptoCtx :=
    Entails.trans hm (cliMkMallocngGib2OnExit_ctx_to_cpuCrypto onExit
      (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ)
  have hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag :=
    Entails.trans hcpu_crypto
      (Entails.trans (by unfold CliCpuCryptoCtx; sep_frame : CliCpuCryptoCtx ⊢ AtomSep.cpuLse)
        (VerifiedLibraries.RustStd.lseFlagGuard_of_cpuLse lseFlag))
  have hpmull : ctx ⊢ AtomSep.cpuPmull :=
    Entails.trans hcpu_crypto (by unfold CliCpuCryptoCtx; sep_frame)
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
    cas_ok := AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcas_c hlse_cpu))
      (aarch64_cas4_acq_sym_ok dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE
        hfull.extra.sym_cas4_acq)
    swp_ok := AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hswp_c hlse_cpu))
      (aarch64_swp4_rel_sym_ok dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING
        hfull.extra.sym_swp4_rel)
    hwcap_ok := cli_getauxval_hwcap_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm
    pmull_ok := fun _ => hpmull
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
