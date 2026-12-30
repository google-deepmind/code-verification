/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfAuthDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit

/-!
# `.gib2` SPQR Unpooled Leaves & `spqr::initial_state` Link Contracts (`Cli.LinkExtSpqrPool3`)

Part of [LibsignalBinary](../../../README.md).

Discharges `cli_decode_varint_slow_ok`, `cli_sha256_compress_spqr_ok`, unpooled `.gib2` leaf bundles
(`cliSpqrKdfAuthExtDeps`, `cliSpqrPolyExtDeps`, `cli_poly_{encoder,decoder}_into_pb_gib2_ok`,
`cliSpqrInitApiDeps`), and `spqr::initial_state` contracts (`cli_spqr_initial_state_*`,
`cliProtocolExtSpqr_holds`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName AbiCallOk Entails
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (Params PolyEncoder PolyDecoder libsignalSpqrParams)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Defs (spqrInitialStateSym SpqrByteVecOwn ParamsOwn)
open LibsignalBinary.Proofs.Spqr.PolyCodec (intoPbPhysCost intoPbSlotsCost encIntoPbReqs decIntoPbReqs)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx SpqrInitApiDeps initPqRatchetState)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrInitB2A cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded cliStartupPlacement_of_full
  libsignalCliStaticLoaded_to_nonProtocol nonProtocol_to_noMlKem
  noMlKem_to_cryptoSym noMlKem_to_memcpy noMlKem_to_runtime noMlKem_to_spqrExtRo
  noMlKem_to_spqrFull noMlKem_to_wire cli_memcpy_uninit_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit (spqrInitialStateNoNullSpec)

/-! ## 1. `cli_decode_varint_slow_ok`, `cli_sha256_compress_spqr_ok`, & `cliGib2_heap_le_max` -/

/-- Polymorphic `decode_varint_slow` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_decode_varint_slow_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hwire : Wire.Spec.WireSatisfiesModule pl) (m : MallocngIface onExit pl)
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ m.Ctx) (h64 : 64 ≤ m.reallocStackNeed) :
    Protocol.CodecsProst4.DecodeVarintSlowOk onExit pl ctx m :=
  Protocol.PoolAlloc4d.decodeVarintSlowOk_of_atom
    (LinkExtProtocol1.protocolExtWire_of_loaded hrt (noMlKem_to_runtime hstat) hwire
      (noMlKem_to_wire hstat) m hm h64)
    (LinkExtProtocol1.spqrFullLoadedCtx_to_varintSlow (noMlKem_to_spqrFull hstat))
    hfull.protocolFull.sym_spqr_varint_slow hfull.protocolFull.ven_spqr_varint_slow

/-- Polymorphic `decode_varint_slow` contract for any `m` satisfying `64 ≤ m.reallocStackNeed`. -/
theorem cli_decode_varint_slow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx] (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : Wire.Spec.WireSatisfiesModule pl)
    (m : MallocngIface onExit pl)
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ m.Ctx) (h64 : 64 ≤ m.reallocStackNeed) :
    Protocol.CodecsProst4.DecodeVarintSlowOk onExit pl ctx m :=
  cli_decode_varint_slow_of_nonProtocolNoMlKem hfull hrt hwire m
    (nonProtocol_to_noMlKem hstat) hm h64

private theorem sha256StateBytes_eq_shaStateBytes (st : CryptoGames.HMAC.ShaState) :
    Crypto.Sha2.Compress256.sha256StateBytes st = Spqr.KdfPure.shaStateBytes st := by
  rcases st with ⟨l, hl⟩
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem reaches_open_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {Q : BitVec 64 → SepProp}
    (h : φ → AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ R) Q) :
    AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) Q :=
  AtomSep.Reaches.mono_pre (by sep_perm) (AtomSep.Reaches.pure_left h)

/-- `onExit`-polymorphic `sha256CompressSpec` over `CliNonProtocolNoMlKemLoaded` (`stackNeed = 208`). -/
theorem cli_sha256_compress_spqr_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : CryptoGames.HMAC.ShaState)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr Spqr.Defs.extSha256CompressSym) ctx
      (Spqr.KdfPure.sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [Spqr.KdfPure.sha256CompressSpec]
  refine reaches_open_pure_4th fun ⟨hx0, _, _, hx1, hlen, _, _⟩ => ?_
  have hok := ((Crypto.Top.crypto_full_satisfies hfull.cryptoFull).sym.compress256_ok stPtr blkPtr dq st bs rb.x2.toNat
    (noMlKem_to_cryptoSym hstat) (by decide)
    (LinkExtSpqrHwcapAes.cli_getauxval_hwcap_callee_emp_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm)).frame
    (Crypto.Sha2.Compress512.Sha512HwStorageInv pl)
  change AtomSep.Reaches onExit (pl.symAddr Crypto.Sha2.Compress256.compress256Sym) _ _
  refine AtomSep.Reaches.conseq ?_ (fun _ => ?_) (hok rb 208 hsp (Nat.le_refl 208))
  · dsimp only [AtomSep.AbiSpec.frame, Crypto.Sha2.Compress256.compress256Spec,
      Crypto.Sha2.Compress256.sha256StateAt, cliShaHwStorageInv]
    rw [sha256StateBytes_eq_shaStateBytes st]
    have hp : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 rb.x2.toNat ∧
        bs.length = 64 * rb.x2.toNat := ⟨hx0, hx1, by simp [BitVec.ofNat_toNat], hlen⟩
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm))))
  · refine AtomSep.sepConj_mono_right _ (sepExists_mono fun _ => AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    dsimp only [AtomSep.AbiSpec.frame, Crypto.Sha2.Compress256.compress256Spec,
      Crypto.Sha2.Compress256.sha256StateAt, cliShaHwStorageInv, realCrypto]
    rw [HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress,
      sha256StateBytes_eq_shaStateBytes]; sep_perm

/-- Discharges `Spqr.KdfPure.sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl)` (`stackNeed = 208`). -/
theorem cli_sha256_compress_spqr_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr blkPtr : BitVec 64) (dq : Dfrac) (st : CryptoGames.HMAC.ShaState) (bs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    AbiCallOk onExit (pl.symAddr Spqr.Defs.extSha256CompressSym) ctx
      (Spqr.KdfPure.sha256CompressSpec realCrypto.F (cliShaHwStorageInv pl) stPtr blkPtr dq st bs 208) :=
  cli_sha256_compress_spqr_of_nonProtocolNoMlKem hfull i sp0 γ (nonProtocol_to_noMlKem hstat) hm
    stPtr blkPtr dq st bs

/-- `onExit`-polymorphic `cliMkMallocngGib2OnExit` heap availability implies `pa ≤ MAX_MALLOC_REQ`. -/
theorem cliGib2_heap_le_max_onExit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs)
    (sp0 : BitVec 64) (γ : GName) (pa sa : Nat) :
    (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa ⊢
      ⌜pa ≤ MAX_MALLOC_REQ⌝ :=
  Entails.trans (AtomSep.sepConj_elim_left _ _)
    (Spqr.Top.mkMallocngIfaceGib2_heap_le_max hfull.mallocng
      (MainExecStartup1.cliMuslAllocDepsGib2 onExit hfull.cliAll hfull.extra.sym_errno)
      (AtomSep.Process.execveAuxvPtr sp0 (MainExecStartup1.cliInputs0 i))
      (Runtime.StartupCli.Defs.transparentAuxvEntries (MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (Runtime.StartupCli.Defs.transparentRandomAddr (MainExecStartup1.cliInputs0 i))
      (MainExecStartup1.cliInputs0 i).init.auxv.randomBytes 0#8 γ pa sa)

/-- `cliMkMallocngGib2` heap availability implies `pa ≤ MAX_MALLOC_REQ`. -/
theorem cliGib2_heap_le_max {pl : LinkPlacement} {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (pa sa : Nat) :
    (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap pa sa ⊢
      ⌜pa ≤ MAX_MALLOC_REQ⌝ :=
  cliGib2_heap_le_max_onExit hfull i sp0 γ pa sa

/-! ## 2. Unpooled `.gib2` SPQR Leaf Bundles, `cliSpqrInitApiDeps`, & `spqr::initial_state` -/

@[expose] def unpooledEncIntoPbPhys (enc : PolyEncoder) : Nat := 2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc)
@[expose] def unpooledEncIntoPbSlots (enc : PolyEncoder) : Nat := 2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc)
@[expose] def unpooledDecIntoPbPhys (dec : PolyDecoder) : Nat := mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts)
@[expose] def unpooledDecIntoPbSlots (dec : PolyDecoder) : Nat := mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts)

private theorem mem_le_max_of_intoPbPhysCost {rs : List Nat} {pa : Nat}
    (hcost : intoPbPhysCost rs ≤ pa) (hpa : pa ≤ MAX_MALLOC_REQ) : ∀ r ∈ rs, r ≤ MAX_MALLOC_REQ := by
  induction rs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    dsimp only [intoPbPhysCost] at hcost; intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · by_cases hx : r = 0
      · subst hx; decide
      · simp only [hx, ↓reduceIte] at hcost; exact Spqr.InitApiDefs.req_le_max_of_phys_avail (by omega) (Or.inr hpa)
    · exact ih (by omega) r hmem

private theorem pack_exact_rem {R1 R2 : SepProp} {H : Nat → Nat → SepProp} (pa sa pn sln : Nat) :
    (R1 ∗ R2 ∗ H (pa - pn) (sa - sln)) ⊢
      ∃ₛ pa', ∃ₛ sa', ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗ R1 ∗ R2 ∗ H pa' sa' := by
  refine Entails.trans ?_ (sepExists_intro _ (pa - pn)); refine Entails.trans ?_ (sepExists_intro _ (sa - sln))
  exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl

private theorem mallocPhysCost_tiny {req : Nat} (h : req ≤ 19797) : mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  simp only [show req < 131052 by omega, ↓reduceIte]; exact Nat.min_eq_right (by omega)

private theorem optAllocPhysCost_le_tiny {req cap : Nat} (h : req ≤ cap) (hc : cap ≤ 19797) :
    Spqr.KdfConcat.optAllocPhysCost req ≤ 131072 + 48 * cap := by
  unfold Spqr.KdfConcat.optAllocPhysCost; split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]

private theorem optAllocSlotsCost_le_32 (req : Nat) : Spqr.KdfConcat.optAllocSlotsCost req ≤ 32 := by
  unfold Spqr.KdfConcat.optAllocSlotsCost mallocSlotsCost; split <;> [omega; (split <;> omega)]

private theorem spqrRawParamsOwn_eq_paramsOwn_b2a
    (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac) (unauth : Bool) (authKey : List (BitVec 8)) (hlen : authKey.length = 32) :
    Protocol.DefsSpecsWire.SpqrRawParamsOwn ptr authKeyPtr dqParams dqKey authKey
      (if unauth then 0xffffffff#32 else 25000#32) 2000#32 1#32 1#32 1#32 =
    ParamsOwn ptr authKeyPtr dqParams dqKey (libsignalSpqrParams unauth .b2a (CryptoGames.HKDF.bytesToKey32 authKey)) := by
  unfold Protocol.DefsSpecsWire.SpqrRawParamsOwn ParamsOwn libsignalSpqrParams
    CryptoVerification.LibsignalSpqrV1.libsignalChainParams CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
    CryptoVerification.LibsignalSpqrV1.Direction.toI32 CryptoVerification.LibsignalSpqrV1.Version.toI32
  dsimp only; rw [HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.keyToBytes32_bytesToKey32 hlen]; cases unauth <;> rfl

private theorem gib2_with_pa_bound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    {ctx : SepProp} {pc : BitVec 64} {spec : AtomSep.AbiSpec} {pa sa pn : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (sp0 : BitVec 64) (γ : GName)
    (hheap : ∀ rb, spec.pre rb ⊢
      (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa)
    (hpn : ∀ rb, spec.pre rb ⊢ ⌜pn ≤ pa⌝)
    (hk : pa ≤ MAX_MALLOC_REQ → pn ≤ pa → AbiCallOk onExit pc ctx spec) :
    AbiCallOk onExit pc ctx spec := fun rb cap hsp hneed =>
  let drop3 {P : SepProp} (h : spec.pre rb ⊢ P) :
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ spec.pre rb ⊢ P :=
    Entails.trans (AtomSep.sepConj_elim_right _ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) h))
  AtomSep.Reaches.mono_pre
    (Common.AtomSepHoareBase.keep_pure
      (Entails.trans (drop3 (hheap rb)) (cliGib2_heap_le_max_onExit hfull i sp0 γ pa sa)))
    (AtomSep.Reaches.pure_left fun hpa =>
      AtomSep.Reaches.mono_pre (Common.AtomSepHoareBase.keep_pure (drop3 (hpn rb)))
        (AtomSep.Reaches.pure_left fun hphys => hk hpa hphys rb cap hsp hneed))

section CliGib2NoMlKem

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [hpers : SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)

section CliGib2NoMlKemNoLog

variable (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
include hfull hrt hpers hstat hm

/-- `onExit`-polymorphic `SpqrKdfAuthExtDeps` over `CliNonProtocolNoMlKemLoaded`. -/
theorem cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx m m.mallocStackNeed 4928 m.freeStackNeed 208 :=
  let hrt_ctx := noMlKem_to_runtime hstat
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  { shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hrt.rust_alloc_ok m pa sa hrt_ctx hm
    alloc_zeroed_ok :=
      LinkExtSpqrEnv.cli_rust_alloc_zeroed_gib2_10908_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
    dealloc_ok := fun ptr req pa sa => hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm
    memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat
    memset_ok := LinkExtSpqrEnv.cli_memset_of_nonProtocolNoMlKem hfull hstat
    compress_ok := fun pa sa stPtr blkPtr dq st bs =>
      Protocol.PoolAllocRatchet2a.abiCallOk_frame_conseq
        ((cliMkMallocngGib2RawOnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Heap pa sa)
        (cli_sha256_compress_spqr_of_nonProtocolNoMlKem hfull i sp0 γ hstat hm stPtr blkPtr dq st bs)
        (Nat.le_refl 208)
        (fun _ => by dsimp only [Spqr.KdfPure.sha256CompressSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
        (fun _ _ => by dsimp only [Spqr.KdfPure.sha256CompressSpec, m, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm) }

/-- `onExit`-polymorphic `SpqrPolyExtDeps` over `CliNonProtocolNoMlKemLoaded`. -/
theorem cliSpqrPolyExtDeps_of_nonProtocolNoMlKem :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    Spqr.PolyBase.SpqrPolyExtDeps onExit pl ctx m m.mallocStackNeed m.freeStackNeed m.reallocStackNeed := by
  intro m; have hrt_ctx := noMlKem_to_runtime hstat
  have hmax64 : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by
    dsimp [m, cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame,
      mkMallocngIfaceGib2, MainExecStartup1.cliMuslAllocDepsGib2,
      VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt]; decide
  exact { shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
          alloc_ok := fun pa sa => hrt.rust_alloc_ok m pa sa hrt_ctx hm
          dealloc_ok := fun ptr req pa sa => hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm
          realloc_ok := fun ptr bs oldReq pa sa => hmax64 ▸ hrt.rust_realloc_ok m ptr bs oldReq pa sa hrt_ctx hm
          memset_ok := LinkExtSpqrEnv.cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat
          memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat
          memmove_ok := LinkExtSpqrEnv.cli_memmove_in_buf_of_nonProtocolNoMlKem hfull hstat }

theorem cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr Spqr.PolyBase.polyEncoderIntoPbAtom.id) ctx
      (Spqr.StatesDefs.polyEncoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr enc pa sa
        (unpooledEncIntoPbPhys enc) (unpooledEncIntoPbSlots enc)
        (224 + max m.mallocStackNeed (32 + m.freeStackNeed))) :=
  gib2_with_pa_bound hfull i sp0 γ (pa := pa) (sa := sa) (pn := unpooledEncIntoPbPhys enc)
    (fun _ => by dsimp only [Spqr.StatesDefs.polyEncoderIntoPbCallSpec]; sep_cancel)
    (fun _ => by dsimp only [Spqr.StatesDefs.polyEncoderIntoPbCallSpec]; sep_frame) fun hpa hphys =>
    have hmax := mem_le_max_of_intoPbPhysCost (rs := encIntoPbReqs enc)
      (by dsimp only [unpooledEncIntoPbPhys] at hphys; omega) hpa
    abiCallOk_conseq ((spqr_full_satisfies hfull.spqrFull).poly_encoder_into_pb_ok _ outPtr selfPtr enc pa sa _ _ _
        (noMlKem_to_spqrFull hstat)
        (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)) (Nat.le_refl _)
      (fun _ => by
        dsimp only [Spqr.StatesDefs.polyEncoderIntoPbCallSpec, Spqr.PolyCodec.polyEncoderIntoPbSpec,
          unpooledEncIntoPbPhys, unpooledEncIntoPbSlots]
        exact pure_sepConj_elim_left fun ⟨h0, h1, ho, _, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, ho, hmax, hp, hs⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [Spqr.StatesDefs.polyEncoderIntoPbCallSpec, Spqr.PolyCodec.polyEncoderIntoPbSpec,
          unpooledEncIntoPbPhys, unpooledEncIntoPbSlots]
        exact pack_exact_rem pa sa _ _)

theorem cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr Spqr.PolyBase.polyDecoderIntoPbAtom.id) ctx
      (Spqr.StatesDefs.polyDecoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr dec pa sa
        (unpooledDecIntoPbPhys dec) (unpooledDecIntoPbSlots dec)
        (160 + max m.mallocStackNeed (32 + m.freeStackNeed))) :=
  gib2_with_pa_bound hfull i sp0 γ (pa := pa) (sa := sa) (pn := unpooledDecIntoPbPhys dec)
    (fun _ => by dsimp only [Spqr.StatesDefs.polyDecoderIntoPbCallSpec]; sep_cancel)
    (fun _ => by dsimp only [Spqr.StatesDefs.polyDecoderIntoPbCallSpec]; sep_frame) fun hpa hphys =>
    have hmax : ∀ s ∈ dec.pts, s.vec.length * 4 ≤ MAX_MALLOC_REQ := fun s hs =>
      mem_le_max_of_intoPbPhysCost (rs := decIntoPbReqs dec.pts)
        (by dsimp only [unpooledDecIntoPbPhys] at hphys; omega) hpa _ (List.mem_map_of_mem hs)
    abiCallOk_conseq ((spqr_full_satisfies hfull.spqrFull).poly_decoder_into_pb_ok _ outPtr selfPtr dec pa sa _ _ _
        (noMlKem_to_spqrFull hstat)
        (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)) (Nat.le_refl _)
      (fun _ => by
        dsimp only [Spqr.StatesDefs.polyDecoderIntoPbCallSpec, Spqr.PolyCodec.polyDecoderIntoPbSpec,
          unpooledDecIntoPbPhys, unpooledDecIntoPbSlots]
        exact pure_sepConj_elim_left fun ⟨h0, h1, ho, _, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, ho, hmax, hp, hs⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [Spqr.StatesDefs.polyDecoderIntoPbCallSpec, Spqr.PolyCodec.polyDecoderIntoPbSpec,
          unpooledDecIntoPbPhys, unpooledDecIntoPbSlots]
        exact pack_exact_rem pa sa _ _)

/-- `onExit`-polymorphic `SpqrInitApiDeps` over `CliNonProtocolNoMlKemLoaded`. -/
def cliSpqrInitApiDeps_of_nonProtocolNoMlKem :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    SpqrInitApiDeps realCrypto.F onExit pl ctx m :=
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  let hrt_ctx := noMlKem_to_runtime hstat; let hspqr := noMlKem_to_spqrFull hstat
  let updSN := 1392 + m.mallocStackNeed + 4928 + 208 + m.freeStackNeed
  let encSN := 224 + max m.mallocStackNeed (32 + m.freeStackNeed)
  let decSN := 160 + max m.mallocStackNeed (32 + m.freeStackNeed)
  { allocSN := m.mallocStackNeed, authNewSN := 96 + Nat.max 4928 (Nat.max updSN m.freeStackNeed)
    intoPbSN := Spqr.StatesIntoPbBase.statesIntoPbStackNeed encSN decSN m.mallocStackNeed m.freeStackNeed
    encSN := Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed m.mallocStackNeed
    dropPqSN := 96 + m.freeStackNeed
    authNewPhys := Spqr.KdfAuthDefs.authNewPhysNeed, authNewSlots := Spqr.KdfAuthDefs.authNewSlotsNeed
    intoPbPhys := Spqr.StatesIntoPbBase.statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys
    intoPbSlots := Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots
    encPhys := Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
    encSlots := Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed
    shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hrt.rust_alloc_ok m pa sa hrt_ctx hm
    memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem (onExit := onExit) hfull hstat
    auth_new_ok := fun outP vecP rk pa sa ho1 ho2 ho3 hv1 hv2 hv3 =>
      (spqr_full_satisfies hfull.spqrFull).auth_new_for_init_ok outP vecP rk pa sa hspqr
        (noMlKem_to_spqrExtRo hstat)
        (cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
        (fun p s => Entails.trans (cliGib2_heap_le_max_onExit hfull i sp0 γ p s) (by
          rw [← AtomSep.sepConj_emp ⌜p ≤ MAX_MALLOC_REQ⌝,
            ← AtomSep.sepConj_emp ⌜p ≤ VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT⌝]
          exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left (Nat.le_trans hp (by decide)) Entails.rfl))
        (Nat.le_refl updSN) (Nat.le_refl _) ho1 ho2 ho3 hv1 hv2 hv3
    states_into_pb_ok := fun selfP sretP st pa sa _ _ _ _ =>
      Spqr.PoolAlloc5a2.states_into_pb_heapMax_ok m hfull.spqrFull hspqr unpooledEncIntoPbPhys unpooledEncIntoPbSlots
        unpooledDecIntoPbPhys unpooledDecIntoPbSlots encSN decSN m.mallocStackNeed m.freeStackNeed
        (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full) (hrt.rust_no_alloc_shim_ok hrt_ctx)
        (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
        (fun oP sP enc a s _ _ _ _ =>
          cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP enc a s)
        (fun oP sP dec a s _ _ _ _ =>
          cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP dec a s)
        (cliGib2_heap_le_max_onExit hfull i sp0 γ) selfP sretP st pa sa
    encode_to_vec_ok := fun outP selfP dq st pa sa _ _ _ _ =>
      Spqr.Top.pq_ratchet_encode_to_vec_heapMax_ok m hfull.spqrFull m.mallocStackNeed hspqr
        (noMlKem_to_memcpy hstat) (hrt.rust_no_alloc_shim_ok hrt_ctx)
        (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
        (cliGib2_heap_le_max_onExit hfull i sp0 γ) outP selfP dq st pa sa
    drop_pq_state_ok := fun ptr st pa sa _ _ =>
      (spqr_full_satisfies hfull.spqrFull).drop_pq_ratchet_state_pb_ok m ptr st pa sa m.freeStackNeed hspqr
        (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm) }

private theorem cliSpqrInitApiDeps_noMlKem_budgets_le (params : Params)
    (hlen : params.authKey.length ≤ 1024) :
    let deps := cliSpqrInitApiDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
    Spqr.InitApiDefs.initialStatePhysNeed realCrypto.F realPqxdhPrims.K
        deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ 1529968 + 192 * params.authKey.length ∧
      Spqr.InitApiDefs.initialStateSlotsNeed realCrypto.F realPqxdhPrims.K
        deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ 352 ∧
      Spqr.InitApiDefs.initialStateStackNeed deps.allocSN deps.authNewSN
        deps.intoPbSN deps.encSN deps.dropPqSN ≤ 42000 := by
  intro deps
  have hstk : Spqr.InitApiDefs.initialStateStackNeed deps.allocSN deps.authNewSN
      deps.intoPbSN deps.encSN deps.dropPqSN ≤ 42000 := by
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    have ⟨hms, hfs⟩ : m.mallocStackNeed = 4880 ∧ m.freeStackNeed = 1680 := ⟨rfl, rfl⟩
    dsimp only [deps, cliSpqrInitApiDeps_of_nonProtocolNoMlKem]; rw [hms, hfs]; decide
  dsimp only [deps, cliSpqrInitApiDeps_of_nonProtocolNoMlKem,
    Spqr.InitApiDefs.initialStatePhysNeed, Spqr.InitApiDefs.initialStateSlotsNeed]
  cases _ : params.version with
  | v0 => exact ⟨Nat.zero_le _, Nat.zero_le _, hstk⟩
  | v1 =>
    dsimp only [Spqr.InitApiDefs.initInnerPhysNeed, Spqr.InitApiDefs.initInnerSlotsNeed,
      Spqr.KdfAuthDefs.authNewPhysNeed, Spqr.KdfAuthDefs.authNewSlotsNeed,
      Spqr.KdfAuthUpdate.authUpdatePhysNeed, Spqr.KdfAuthUpdate.authUpdateSlotsNeed]
    simp only [show 32 + params.authKey.length ≤ MAX_MALLOC_REQ by unfold MAX_MALLOC_REQ; omega, ↓reduceIte]
    have hp_cl : Spqr.InitApiDefs.optAllocPhysCost params.authKey.length ≤
        131072 + 48 * params.authKey.length := optAllocPhysCost_le_tiny (Nat.le_refl _) (by omega)
    have hp_ak32 := optAllocPhysCost_le_tiny (req := 32 + params.authKey.length) (Nat.le_refl _) (by omega)
    have hp_into : Spqr.StatesIntoPbBase.statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys
        (Spqr.InitApiDefs.initInnerInitState realCrypto.F params.direction params.authKey) ≤ 149504 := by
      cases _ : params.direction <;>
        simp only [Spqr.InitApiDefs.initInnerInitState, Spqr.StatesIntoPbBase.statesIntoPbPhysNeed] <;> decide
    have hs_into : Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots
        (Spqr.InitApiDefs.initInnerInitState realCrypto.F params.direction params.authKey) ≤ 32 := by
      cases _ : params.direction <;>
        simp only [Spqr.InitApiDefs.initInnerInitState, Spqr.StatesIntoPbBase.statesIntoPbSlotsNeed] <;> decide
    have henc_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)).length ≤ params.authKey.length + 1176 := by
      have hinner_le := CryptoVerification.SpqrV1.Top.StateSize.initInner_spqrDeps_raw_le
        (F := realCrypto.F) (K := realPqxdhPrims.K) (v := .v1) (dir := params.direction)
        (authKey := params.authKey)
        (inner? := some (Spqr.InitApiDefs.initInnerInitState realCrypto.F params.direction params.authKey).into_pb)
        (by cases params.direction <;> rfl)
      have hlen_e := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
      have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState
          (initPqRatchetState realCrypto.F realPqxdhPrims.K params) =
          params.authKey.length + 0 + CryptoVerification.SpqrV1.Top.StateSize.optRaw
            CryptoVerification.SpqrV1.Top.StateSize.rawPqInner
            (Spqr.StatesRecvDefs.initInnerPbVal realCrypto.F realPqxdhPrims.K .v1 params.direction params.authKey) := rfl
      rw [Spqr.InitApiDefs.initInnerPbVal_v1] at hraw; simp only [Option.map] at hinner_le; omega
    have hp_enc : Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
        (initPqRatchetState realCrypto.F realPqxdhPrims.K params) ≤
        131072 + 48 * (params.authKey.length + 1176) := by
      unfold Spqr.ProtoEncodeStateBase.pqRatchetEncodePhysNeed
      split <;> [omega; (rw [mallocPhysCost_tiny (by omega)]; omega)]
    have hs_enc := Spqr.ProtoEncodeStateBase.pqRatchetEncodeSlotsNeed_le_32
      (initPqRatchetState realCrypto.F realPqxdhPrims.K params)
    have ⟨hs_cl, hs_ak32⟩ : Spqr.InitApiDefs.optAllocSlotsCost params.authKey.length ≤ 32 ∧
        Spqr.KdfConcat.optAllocSlotsCost (32 + params.authKey.length) ≤ 32 :=
      ⟨optAllocSlotsCost_le_32 _, optAllocSlotsCost_le_32 _⟩
    have ⟨ep32, ep53, ep64, es32, es53, es64⟩ : mallocPhysCost 32 = 132608 ∧
        mallocPhysCost 53 = 133616 ∧ mallocPhysCost 64 = 134144 ∧
        mallocSlotsCost 32 = 32 ∧ mallocSlotsCost 53 = 32 ∧ mallocSlotsCost 64 = 32 := by decide
    exact ⟨by rw [ep32, ep53, ep64]; omega, by rw [es32, es53, es64]; omega, hstk⟩

end CliGib2NoMlKemNoLog

attribute [local irreducible] cliSpqrInitApiDeps_of_nonProtocolNoMlKem

section CliGib2NoMlKemWithLog

variable (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
include hfull hrt hpers hstat hlog hm

private theorem cli_spqr_initial_state_core_noMlKem_ok (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp)
    (pa sa physBudget slotsBudget stackBudget : Nat)
    (hlen : params.authKey.length ≤ 1024)
    (hphys_bud : 1529968 + 192 * params.authKey.length ≤ physBudget)
    (hslots_bud : 352 ≤ slotsBudget) (hstk_bud : 42000 ≤ stackBudget) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateNoNullSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa physBudget slotsBudget stackBudget) := by
  intro m; let deps := cliSpqrInitApiDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  have ⟨hp_need, hs_need, hstk_need⟩ :=
    cliSpqrInitApiDeps_noMlKem_budgets_le hfull hrt i sp0 γ hstat hm params hlen
  refine abiCallOk_conseq
    (LinkExtSpqrPoolInit.spqr_initial_state_noNull_sym_ok realCrypto.F realPqxdhPrims.K m deps
      paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa hfull.spqrFull.initApi
      (Entails.trans (noMlKem_to_spqrFull hstat) (by extract_loaded_ctx))
      hlog (Or.inl (by unfold MAX_MALLOC_REQ; omega)))
    (Nat.le_trans hstk_need hstk_bud)
    (fun _ => by
      dsimp only [spqrInitialStateNoNullSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h8, hsal, hsb, hlt, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨h0, h8, hsal, hsb, hlt, by dsimp only [deps]; omega,
          by dsimp only [deps]; omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [spqrInitialStateNoNullSpec]
      exact sepExists_mono fun pa' => sepExists_mono fun sa' => pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ =>
        pure_sepConj_intro_left ⟨by dsimp only [deps] at hpa'; omega,
          by dsimp only [deps] at hsa'; omega⟩ Entails.rfl)

/-- `onExit`-polymorphic `spqrInitialStateB2ACallSpec` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_initial_state_b2a_bounded_of_nonProtocolNoMlKem (physBudget slotsBudget : Nat)
    (hphys_bud : 1536112 ≤ physBudget := by decide) (hslots_bud : 352 ≤ slotsBudget := by decide)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) physBudget slotsBudget
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail) := by
  intro m rb cap hsp hneed
  refine AtomSep.Reaches.assert_pure (φ := authKey.length = 32)
    (by dsimp only [Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec]; sep_frame) fun hlen32 => ?_
  let params := libsignalSpqrParams unauth .b2a (CryptoGames.HKDF.bytesToKey32 authKey)
  have hlen_p : params.authKey.length = 32 := by
    simp [params, libsignalSpqrParams, CryptoGames.HMAC.keyToBytes32]
  have hres : Spqr.StatesRecvDefs.initialStateRes realCrypto.F realPqxdhPrims.K params =
      .ok (cliSpqrInitB2A unauth authKey) := by
    unfold Spqr.StatesRecvDefs.initialStateRes; rw [LinkBudgets.cliSpqrInitB2A_initialState_ok unauth authKey]
  refine abiCallOk_conseq (spec' := Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) physBudget slotsBudget
      paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail)
    (cli_spqr_initial_state_core_noMlKem_ok hfull hrt i sp0 γ hstat hlog hm paramsPtr authKeyPtr sretPtr
      dqParams dqKey params AtomSep.emp physAvail slotsAvail physBudget slotsBudget
      (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) (by omega) (by omega) hslots_bud (by omega))
    (Nat.le_refl _) (fun _ => by
      dsimp only [Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec, spqrInitialStateNoNullSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx8, _, _, hs_al, hs_bnd, hpa, hsa⟩ => ?_
      rw [spqrRawParamsOwn_eq_paramsOwn_b2a _ _ _ _ unauth authKey hlen32]
      exact pure_sepConj_intro_left ⟨hx0, hx8, hs_al, hs_bnd, by rw [hlen_p]; decide, hpa, hsa⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec, spqrInitialStateNoNullSpec]
      rw [hres]; dsimp only [Spqr.Defs.ByteVecResultOwn]
      have hvec_eq : SpqrByteVecOwn m.Block (sretPtr + 8#64) .full (cliSpqrInitB2A unauth authKey) =
          Protocol.DefsLayout.RustVecU8Own m.Block (sretPtr + 8#64) .full (cliSpqrInitB2A unauth authKey) := rfl
      rw [hvec_eq, spqrRawParamsOwn_eq_paramsOwn_b2a _ _ _ _ unauth authKey hlen32]
      refine sepExists_mono fun pa' => sepExists_mono fun sa' => pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h ?_
      rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
      exact pure_sepConj_elim_left fun _ => by dsimp only [params]; sep_perm)
    rb cap hsp hneed

/-- `onExit`-polymorphic bounded `spqr::initial_state` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_initial_state_bounded_of_nonProtocolNoMlKem (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp) (pa sa : Nat)
    (hlen : params.authKey.length ≤ 1024) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (ExtDepsProtocol3.spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) :=
  abiCallOk_conseq
    (cli_spqr_initial_state_core_noMlKem_ok hfull hrt i sp0 γ hstat hlog hm paramsPtr authKeyPtr sretPtr
      dqP dqK params ePre pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
      hlen (by dsimp only [cliProtocolOps]; omega) (by dsimp only [cliProtocolOps]; decide)
      (by dsimp only [cliProtocolOps]; decide)) (Nat.le_refl _)
    (fun _ => by
      dsimp only [ExtDepsProtocol3.spqrInitialStateSpec, spqrInitialStateNoNullSpec,
        ExtDepsProtocolLayout.SpqrParamsOwn, ParamsOwn]
      exact pure_sepConj_elim_left fun ⟨h0, h8, _, _, _, hsal, hsb, _, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨h0, h8, hsal, hsb, by omega, hpa, hsa⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [ExtDepsProtocol3.spqrInitialStateSpec, spqrInitialStateNoNullSpec,
        ExtDepsProtocolLayout.SpqrParamsOwn, ParamsOwn, ExtDepsProtocolLayout.SpqrByteVecResultOwn,
        Spqr.Defs.ByteVecResultOwn, ExtDepsProtocol3.spqrInitialStateRes,
        Spqr.StatesRecvDefs.initialStateRes, SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
      exact Entails.rfl)

/-- `onExit`-polymorphic `CliExtProtocol.spqr_initial_state_ok` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_initial_state_of_nonProtocolNoMlKem (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (ExtDepsProtocol3.spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) :=
  fun rb cap hsp hneed => AtomSep.Reaches.assert_pure (φ := params.authKey.length ≤ 1024)
    (by dsimp only [ExtDepsProtocol3.spqrInitialStateSpec]; sep_frame) fun hlen =>
    cli_spqr_initial_state_bounded_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hlog hm
      paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa hlen rb cap hsp hneed

end CliGib2NoMlKemWithLog
end CliGib2NoMlKem

section CliGib2

variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [hpers : SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)

section CliGib2NoLog

variable (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
include hfull hrt hpers hstat hm

/-- Concrete `.gib2` `SpqrKdfAuthExtDeps` on `cliMkMallocngGib2` (reused by `Send1`). -/
theorem cliSpqrKdfAuthExtDeps :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx m m.mallocStackNeed 4928 m.freeStackNeed 208 :=
  cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ (nonProtocol_to_noMlKem hstat) hm

/-- Concrete `.gib2` `SpqrPolyExtDeps` on `cliMkMallocngGib2` (reused by `Send1`). -/
theorem cliSpqrPolyExtDeps :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Spqr.PolyBase.SpqrPolyExtDeps onExit pl ctx m m.mallocStackNeed m.freeStackNeed m.reallocStackNeed :=
  cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ (nonProtocol_to_noMlKem hstat) hm

theorem cli_poly_encoder_into_pb_gib2_ok (outPtr selfPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr Spqr.PolyBase.polyEncoderIntoPbAtom.id) ctx
      (Spqr.StatesDefs.polyEncoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr enc pa sa
        (unpooledEncIntoPbPhys enc) (unpooledEncIntoPbSlots enc)
        (224 + max m.mallocStackNeed (32 + m.freeStackNeed))) :=
  cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm outPtr selfPtr enc pa sa

theorem cli_poly_decoder_into_pb_gib2_ok (outPtr selfPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr Spqr.PolyBase.polyDecoderIntoPbAtom.id) ctx
      (Spqr.StatesDefs.polyDecoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr dec pa sa
        (unpooledDecIntoPbPhys dec) (unpooledDecIntoPbSlots dec)
        (160 + max m.mallocStackNeed (32 + m.freeStackNeed))) :=
  cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm outPtr selfPtr dec pa sa

/-- Concrete `SpqrInitApiDeps` bundle directly on `cliMkMallocngGib2`. -/
def cliSpqrInitApiDeps :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    SpqrInitApiDeps realCrypto.F onExit pl ctx m :=
  cliSpqrInitApiDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ (nonProtocol_to_noMlKem hstat) hm

end CliGib2NoLog

section CliGib2WithLog

variable (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
include hfull hrt hpers hstat hlog hm

/-- `0`-`sorry` concrete `.gib2` contract for `spqrInitialStateB2ACallSpec` at any budget ≥ `(1,536,112, 352)`. -/
theorem cli_spqr_initial_state_b2a_bounded_of_nonProtocol (physBudget slotsBudget : Nat)
    (hphys_bud : 1536112 ≤ physBudget := by decide) (hslots_bud : 352 ≤ slotsBudget := by decide)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) physBudget slotsBudget
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail) :=
  cli_spqr_initial_state_b2a_bounded_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hlog hm physBudget slotsBudget hphys_bud hslots_bud
    paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail

/-- `0`-`sorry` bounded `spqr::initial_state` contract (`params.authKey.length ≤ 1024`). -/
theorem cli_spqr_initial_state_bounded_ok (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp) (pa sa : Nat)
    (hlen : params.authKey.length ≤ 1024) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (ExtDepsProtocol3.spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) :=
  cli_spqr_initial_state_bounded_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hlog hm paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa hlen

/-- `0`-`sorry` `CliExtProtocol.spqr_initial_state_ok` contract (`params.authKey.length ≤ 1024`). -/
theorem cli_spqr_initial_state_of_nonProtocol (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (ExtDepsProtocol3.spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block
        paramsPtr authKeyPtr sretPtr dqP dqK params ePre ePre pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) :=
  cli_spqr_initial_state_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hlog hm paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa

end CliGib2WithLog
end CliGib2

theorem cli_spqr_initial_state_b2a_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (physBudget slotsBudget : Nat)
    (hphys_bud : 1536112 ≤ physBudget := by decide) (hslots_bud : 352 ≤ slotsBudget := by decide)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec cliSpqrInitB2A m.Heap m.Block
        (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) physBudget slotsBudget
        paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail) :=
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol hfull hrt i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hlog hm physBudget slotsBudget
    hphys_bud hslots_bud paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail

theorem cli_spqr_initial_state_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (paramsPtr authKeyPtr sretPtr : BitVec 64)
    (dqP dqK : Dfrac) (params : Params) (ePre : SepProp) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (ExtDepsProtocol3.spqrInitialStateSpec realCrypto.F realPqxdhPrims.K m.Heap m.Block paramsPtr authKeyPtr sretPtr
        dqP dqK params ePre ePre pa sa cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) :=
  cli_spqr_initial_state_of_nonProtocol hfull hrt i Q sp0 γ
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hlog hm paramsPtr authKeyPtr sretPtr
    dqP dqK params ePre pa sa

section CliGib2WireNoMlKem

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (hwire : Wire.Spec.WireSatisfiesModule pl) (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [hpers : SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hfull hrt hwire hpers hstat

/-- `onExit`-polymorphic specialization of `cli_decode_varint_slow_of_nonProtocolNoMlKem`. -/
theorem cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    Protocol.CodecsProst4.DecodeVarintSlowOk onExit pl ctx m :=
  cli_decode_varint_slow_of_nonProtocolNoMlKem hfull hrt hwire _ hstat hm (by
    dsimp [cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame,
      mkMallocngIfaceGib2, MainExecStartup1.cliMuslAllocDepsGib2,
      VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt]; decide)

/-- `onExit`-polymorphic `ProtocolExtSpqr` over `CliNonProtocolNoMlKemLoaded`. -/
theorem cliProtocolExtSpqr_of_nonProtocolNoMlKem (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    Protocol.DefsSpecsWire.ProtocolExtSpqr onExit pl ctx m cliSpqrInitB2A :=
  { decode_varint_slow_ok :=
      cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem hfull hrt hwire i sp0 γ hstat hm
    spqr_initial_state_b2a_ok :=
      cli_spqr_initial_state_b2a_bounded_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hlog hm
        1572864 384 (by decide) (by decide) }

end CliGib2WireNoMlKem

section CliGib2Wire

variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (hwire : Wire.Spec.WireSatisfiesModule pl) (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [hpers : SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
include hfull hrt hwire hpers hstat

/-- Specialization of `cli_decode_varint_slow_ok` to `cliMkMallocngGib2`. -/
theorem cli_decode_varint_slow_gib2_ok
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Protocol.CodecsProst4.DecodeVarintSlowOk onExit pl ctx m :=
  cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem hfull hrt hwire i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm

/-- `ProtocolExtSpqr` on `cliMkMallocngGib2` (`0` `sorry`). -/
theorem cliProtocolExtSpqr_holds (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Protocol.DefsSpecsWire.ProtocolExtSpqr onExit pl ctx m cliSpqrInitB2A :=
  cliProtocolExtSpqr_of_nonProtocolNoMlKem hfull hrt hwire i sp0 γ
    (nonProtocol_to_noMlKem hstat) hlog hm

end CliGib2Wire

end LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
