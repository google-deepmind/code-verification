/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI
public import ProofLib.Object.StaticTypes
public import BugInjection.Proofs.Spec.CliExec.HoareHookBridge -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PlacementExtra -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Protocol.CoreVerify2
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math

/-!
# Stage-1 Crypto & Protocol `StepReaches` Hook Transition Rules (`Stage1HookRules`)

Provides self-contained, `Arm64.State`-level `StepReaches Program.pureMem` hook transition rules
parametric in `s0 : State` and `pl : LinkPlacement`, lifting verified `0-sorry` `AbiCallOk`
contracts from `LibsignalBinary` through `HoareHookBridge.abiCallOk_stepReaches_nosvc_exact`:

1. **`hook_x25519_dh_stepReaches`** (`StaticSecret::diffie_hellman`, `stackNeed = 1808`):
   computes `CryptoGames.RFC7748.x25519 skBs pkBs` into `[sretPtr, sretPtr + 32)`, allowing
   arbitrary aliasing/overlap between `skPtr` and `pkPtr` and preserving all memory outside
   `x25519DhWritableDom s0.sp sretPtr`.
2. **`hook_derive_pk_stepReaches`** (`PrivateKey::derive_public_key_bytes`, `stackNeed = 1920`):
   computes `CryptoGames.RFC7748.x25519Pubkey skBs` into `[sretPtr, sretPtr + 32)`, preserving
   all memory outside `derivePkWritableDom s0.sp sretPtr`.
3. **`hook_verify_sig_stepReaches`** (`PublicKey::verify_signature`, `stackNeed = 9472`):
   computes `if publicKeyVerifySigPure pk msgBs sigBs then 1#64 else 0#64` in `x0` without any
   `mallocng` heap (instantiating `heap _ _ := Sha512HwStorageInv pl ∗ hwcapInv`), using the
   minimal SVC-free loaded context `VerifySigLoadedCtx pl` and preserving all memory outside
   `verifySigWritableDom pl s0.sp s0.tpidrEl0`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails GroundCell GroundHeap
  GroundHoldsAt GroundHoldsExact MachineRegs Reaches SepNoStop SepPersistent SepProp
  SigStateInvState StackBelow UserVaMappedMem
  bupd_frame_l bupd_frame_r bupd_intro bupd_mono bupd_sepConj bupd_trans
  emp memPool pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_uninit_of_full
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  regsOwn sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepNoStop_ptsTo sepNoStop_pure sepNoStop_sepConj sepNoStop_sepExists sepNoStop_tpidrOwn
  tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge (
  MaskedPostRel NoSvcInMem abiCallOk_stepReaches_nosvc_exact
  dom_of_maskMem_perm_r groundHeap_matches_maskMem_of_dom groundHeap_phys_dom_of_matches_maskMem
  maskMem maskMem_cells_of_mem stepReaches_mono
)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.MuslRust (
  ErrnoOwn MuslAllocDepsCtx MuslRustLeavesCtx MuslRustLeavesPlacement
  encodeAuxvPairs errno_locationAtom getauxvalAtom getauxvalSpec getauxval_sym_ok
  lookupAuxvFirst memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memsetAtom memsetUninitSpec memset_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519DiffieHellmanSym x25519PublicKeyFromSecretSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx Curve25519Placement Ed51Rep curve25519_holds x25519Rfc7748DhCallSpec
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (
  AesPlacement getauxvalHwcapSpec getauxvalHwcapSym
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  getauxval_hwcap_atom_ok hwcapCalleeSpec
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Compress512Ctx Compress512Placement Sha512HwStorageInv
  compress512HwSpec compress512Sym compress512_hw_atom_ok sha512StateAt
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCoreCtx ProtocolPlacementCore
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx ProtocolPlacementExtra derivePublicKeyBytesSym
  derive_public_key_bytes_sym_ok x25519PublicFromStaticSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha512CompressBlocksCallSpec x25519PublicFromStaticCallSpec
  x25519PublicFromStaticCallSpec_frameX16
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigPure publicKeyVerifySigSpec publicKeyVerifySigSym
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2 (
  public_key_verify_sig_sym_ok
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (
  chunks128_eq_map_range
)

/-! ## 1. Address Ranges, Memory Predicates, & Shared `Stage1HookPost` -/

/-- Half-open virtual-address range `[base, base + len)` (modulo `2 ^ 64`). -/
@[expose] def inRange (base : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  (a - base).toNat < len

/-- Downward-growing AAPCS64 stack range `[sp - cap, sp)`. -/
@[expose] def stackRange (sp : BitVec 64) (cap : Nat) (a : BitVec 64) : Prop :=
  inRange (sp - BitVec.ofNat 64 cap) cap a

/-- `[base, base + len)` is mapped `Perm.rw` and non-`lazyFree`. -/
@[expose] def WritableRange (m : Memory) (base : BitVec 64) (len : Nat) : Prop :=
  ∀ i, i < len →
    m.perm (base + BitVec.ofNat 64 i) = some Perm.rw ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false

/-- `[base, base + bs.length)` is readable (`r = true`, non-`lazyFree`), non-executable outside
    `frozenDom`, and holds bytes `bs`. Supports `Perm.rw`, `Perm.ro`, and frozen `Perm.rx` inputs. -/
@[expose] def ReadableBytes (m : Memory) (frozenDom : BitVec 64 → Bool)
    (base : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ i (hi : i < bs.length),
    (m.perm (base + BitVec.ofNat 64 i)).r = true ∧
    ((m.perm (base + BitVec.ofNat 64 i)).x = false ∨
      frozenDom (base + BitVec.ofNat 64 i) = true) ∧
    m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
    m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi

/-- Common `Arm64.State`-level post-state invariants guaranteed by all Stage-1 verified
    crypto/protocol hook transitions (`StaticSecret::diffie_hellman`,
    `PrivateKey::derive_public_key_bytes`, `PublicKey::verify_signature`). -/
structure Stage1HookPost (writableDom : BitVec 64 → Prop) (s0 sf : State) : Prop where
  status_eq : sf.status = .Running
  pc_eq : sf.pc = s0.readReg64 Reg.x30
  os_eq : sf.os = s0.os
  tpidrEl0_eq : sf.tpidrEl0 = s0.tpidrEl0
  excl_suffix : sf.exclFails <:+ s0.exclFails
  calleeSaved : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf)
  userVaMapped : UserVaMappedMem sf.mem
  sigStateInv : SigStateInvState sf
  mem_outside : ∀ a, ¬ writableDom a → sf.mem.cells a = s0.mem.cells a
  mem_perm : ∀ a, sf.mem.perm a = s0.mem.perm a
  mem_anon : ∀ a, sf.mem.isAnon a = s0.mem.isAnon a
  mem_lazyFree : ∀ a, sf.mem.isLazyFree a = s0.mem.isLazyFree a
  keepsFrozen : s0.mem.KeepsFrozen sf.mem

namespace Stage1HookPost

theorem mem_nlf {w s0 sf} (h : Stage1HookPost w s0 sf)
    (a : BitVec 64) (h0 : s0.mem.isLazyFree a = false) : sf.mem.isLazyFree a = false := by
  rw [h.mem_lazyFree a, h0]

theorem fs_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.fs = s0.fs :=
  congrArg LinuxOsState.fs h.os_eq

theorem trace_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.trace = s0.trace :=
  congrArg LinuxOsState.trace h.os_eq

theorem brk_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.brk = s0.brk :=
  congrArg LinuxOsState.brk h.os_eq

theorem brkStart_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.brkStart = s0.brkStart :=
  congrArg LinuxOsState.brkStart h.os_eq

theorem physMemAvail_eq {w s0 sf} (h : Stage1HookPost w s0 sf) :
    sf.physMemAvail = s0.physMemAvail :=
  congrArg LinuxOsState.physMemAvail h.os_eq

theorem sigActions_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.sigActions = s0.sigActions :=
  congrArg LinuxOsState.sigActions h.os_eq

theorem sigAltStack_eq {w s0 sf} (h : Stage1HookPost w s0 sf) :
    sf.sigAltStack = s0.sigAltStack :=
  congrArg LinuxOsState.sigAltStack h.os_eq

theorem sigMask_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.sigMask = s0.sigMask :=
  congrArg LinuxOsState.sigMask h.os_eq

theorem sigPending_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.sigPending = s0.sigPending :=
  congrArg LinuxOsState.sigPending h.os_eq

theorem sp_eq {w s0 sf} (h : Stage1HookPost w s0 sf) : sf.sp = s0.sp :=
  h.calleeSaved.sp_eq

theorem exclFails_eq_of_nil {w s0 sf} (h : Stage1HookPost w s0 sf)
    (hnil : s0.exclFails = []) : sf.exclFails = s0.exclFails := by
  have hsuf := h.excl_suffix
  rw [hnil] at hsuf ⊢
  rcases hsuf with ⟨pre, hpre⟩
  cases pre with
  | nil => exact hpre
  | cons _ _ => cases hpre

theorem read8_outside {w s0 sf} (h : Stage1HookPost w s0 sf)
    {a : BitVec 64} (ha : ¬ w a) : sf.mem.read8 a = s0.mem.read8 a := by
  simp only [Mem.read8, h.mem_outside a ha]

theorem vmMeta_eq {w s0 sf} (h : Stage1HookPost w s0 sf) (a : BitVec 64) :
    sf.mem.vmMeta a = s0.mem.vmMeta a := by
  have hperm := h.mem_perm a
  have hanon := h.mem_anon a
  have hlf := h.mem_lazyFree a
  simp only [Mem.vmMeta, Mem.perm, Mem.isAnon, Mem.isLazyFree] at hperm hanon hlf ⊢
  cases hc0 : s0.mem.cells a <;> cases hcf : sf.mem.cells a
  · rfl
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb0 cbf
    rcases cb0 with ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rcases cbf with ⟨_ | ⟨pf, vf⟩, bf⟩ <;>
      simp [hc0, hcf] at hperm hanon hlf ⊢
    rcases v0 with ⟨lf0, an0⟩
    rcases vf with ⟨lff, anf⟩
    simp at hanon hlf
    subst hanon hlf; rfl

theorem mono_writable {w1 w2 s0 sf} (hw : ∀ a, w1 a → w2 a)
    (h : Stage1HookPost w1 s0 sf) : Stage1HookPost w2 s0 sf where
  status_eq := h.status_eq
  pc_eq := h.pc_eq
  os_eq := h.os_eq
  tpidrEl0_eq := h.tpidrEl0_eq
  excl_suffix := h.excl_suffix
  calleeSaved := h.calleeSaved
  userVaMapped := h.userVaMapped
  sigStateInv := h.sigStateInv
  mem_outside a hnw2 := h.mem_outside a (fun hw1 => hnw2 (hw a hw1))
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_lazyFree := h.mem_lazyFree
  keepsFrozen := h.keepsFrozen

end Stage1HookPost

/-! ## 2. Arithmetic, `readBytes`, & `ReadableBytes` Helpers -/

private theorem bv64_add_sub_toNat (base a : BitVec 64) :
    base + BitVec.ofNat 64 (a - base).toNat = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := base.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

private theorem bv64_add_ofNat_sub (base : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 i) - base).toNat = i := by
  have hb := base.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_one_add_ofNat (base : BitVec 64) (k : Nat) :
    (base + 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem inRange_one_iff (base a : BitVec 64) : inRange base 1 a ↔ a = base := by
  unfold inRange
  constructor
  · intro h
    have h0 : (a - base).toNat = 0 := by omega
    have hsub : a - base = 0#64 := BitVec.eq_of_toNat_eq h0
    have h1 := congrArg (· + base) hsub
    simpa [BitVec.sub_add_cancel] using h1
  · rintro rfl
    simp

theorem inRange_iff_noWrap {base : BitVec 64} {len : Nat}
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) (a : BitVec 64) :
    inRange base len a ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  unfold inRange
  have ha := a.isLt
  have hb := base.isLt
  by_cases hle : base.toNat ≤ a.toNat
  · have hsub : (a - base).toNat = a.toNat - base.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    rw [hsub]
    omega
  · have hsub : (a - base).toNat = 2 ^ 64 - base.toNat + a.toNat := by
      rw [BitVec.toNat_sub]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

theorem stackRange_iff {sp : BitVec 64} {cap : Nat} (hcap : cap ≤ sp.toNat) (a : BitVec 64) :
    stackRange sp cap a ↔ sp.toNat - cap ≤ a.toNat ∧ a.toNat < sp.toNat := by
  have hsp := sp.isLt
  have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
  have hsub : (sp - BitVec.ofNat 64 cap).toNat = sp.toNat - cap := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat, hmod]
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, hmod]; exact hcap
  have hnw : (sp - BitVec.ofNat 64 cap).toNat + cap ≤ 2 ^ 64 := by omega
  have h := inRange_iff_noWrap hnw a
  rw [hsub] at h
  simpa only [stackRange, show sp.toNat - cap + cap = sp.toNat by omega] using h

private theorem readBytes_length (m : Memory) :
    ∀ (n : Nat) (base : BitVec 64), (m.readBytes base n).length = n
  | 0, _ => rfl
  | n + 1, base => by
    simp only [Mem.readBytes, List.length_cons, readBytes_length m n (base + 1#64)]

private theorem readBytes_getElem (m : Memory) :
    ∀ (n : Nat) (base : BitVec 64) (i : Nat) (hi : i < n),
      (m.readBytes base n)[i]'(by rw [readBytes_length]; exact hi) =
        m.read8 (base + BitVec.ofNat 64 i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, base, 0, _ => by simp [Mem.readBytes]
  | n + 1, base, i + 1, hi => by
    simp only [Mem.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem m n (base + 1#64) i (Nat.lt_of_succ_lt_succ hi),
        bv64_add_one_add_ofNat]

private theorem readBytes_eq_of_read8 (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (h : ∀ i (hi : i < bs.length), m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes base bs.length = bs := by
  apply List.ext_getElem (readBytes_length m bs.length base)
  intro i hi1 hi2
  rw [readBytes_getElem m bs.length base i hi2]
  exact h i hi2

private theorem leBytes32_read32_eq_readBytes4 (m : Memory) (base : BitVec 64) :
    Arm64.leBytes32 (m.read32 base) = m.readBytes base 4 := by
  set b0 := m.read8 (base + 0#64)
  set b1 := m.read8 (base + 1#64)
  set b2 := m.read8 (base + 2#64)
  set b3 := m.read8 (base + 3#64)
  have hr : m.readBytes base 4 = [b0, b1, b2, b3] := by
    simp only [Mem.readBytes, b0, b1, b2, b3, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  rw [hr]
  change Arm64.leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3]
  unfold Arm64.leBytes32
  have h0 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append]
    simp [hi]
  have h1 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append]
    have h1a : ¬ (8 + i < 8) := by omega
    have h1s : 8 + i - 8 = i := by omega
    simp [h1a, h1s, hi]
  have h2 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append]
    have h2a : ¬ (16 + i < 8) := by omega
    have h2s1 : 16 + i - 8 = 8 + i := by omega
    have h2b : ¬ (8 + i < 8) := by omega
    have h2s2 : 8 + i - 8 = i := by omega
    simp [h2a, h2s1, h2b, h2s2, hi]
  have h3 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_append]
    have h3a : ¬ (24 + i < 8) := by omega
    have h3s1 : 24 + i - 8 = 16 + i := by omega
    have h3b : ¬ (16 + i < 8) := by omega
    have h3s2 : 16 + i - 8 = 8 + i := by omega
    have h3c : ¬ (8 + i < 8) := by omega
    have h3s3 : 8 + i - 8 = i := by omega
    simp [h3a, h3s1, h3b, h3s2, h3c, h3s3]
  simp only [h0, h1, h2, h3]

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, AtomSep.length_leBytes64, List.length_cons, ih]
    omega

theorem ReadableBytes.of_nonExec {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length),
      (m.perm (base + BitVec.ofNat 64 i)).r = true ∧
      (m.perm (base + BitVec.ofNat 64 i)).x = false ∧
      m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs := fun i hi => by
  obtain ⟨hr, hx, hnlf, hb⟩ := h i hi
  exact ⟨hr, Or.inl hx, hnlf, hb⟩

theorem ReadableBytes.of_rw {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (hw : WritableRange m base bs.length)
    (hbs : m.readBytes base bs.length = bs) :
    ReadableBytes m frozenDom base bs := fun i hi => by
  obtain ⟨hp, hnlf⟩ := hw i hi
  refine ⟨by rw [hp]; rfl, Or.inl (by rw [hp]; rfl), hnlf, ?_⟩
  have hg := readBytes_getElem m bs.length base i hi
  rw [← hg]
  simp only [hbs]

theorem ReadableBytes.of_ro {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length),
      m.perm (base + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs := fun i hi => by
  obtain ⟨hp, hnlf, hb⟩ := h i hi
  exact ⟨by rw [hp]; rfl, Or.inl (by rw [hp]; rfl), hnlf, hb⟩

theorem ReadableBytes.of_frozen {m : Memory} {frozenDom : BitVec 64 → Bool}
    {base : BitVec 64} {bs : List (BitVec 8)}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hin : ∀ i, i < bs.length → frozenDom (base + BitVec.ofNat 64 i) = true)
    (hbs : ∀ i (hi : i < bs.length), m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    ReadableBytes m frozenDom base bs := fun i hi => by
  have hf := hin i hi
  obtain ⟨hp, hnlf⟩ := hfrozen _ hf
  refine ⟨?_, Or.inr hf, hnlf, hbs i hi⟩
  rcases hp with h | h <;> rw [h] <;> rfl

/-! ## 3. Ground-Heap Builders, Disjointness, & Postcondition Extraction -/

private def rwSliceHeap (addr : BitVec 64) (bs : List (BitVec 8)) : GroundHeap :=
  { phys := fun a =>
      if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }

private def roSliceHeap (addr : BitVec 64) (bs : List (BitVec 8)) : GroundHeap :=
  { phys := fun a =>
      if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }

private theorem rwSliceHeap_holdsExact (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact (rwSliceHeap addr bs) (ptsTo addr .full bs) :=
  GroundHoldsExact.ptsTo_full addr bs hlen

private theorem roSliceHeap_holdsExact (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact (roSliceHeap addr bs) (ptsTo addr .discarded bs) :=
  GroundHoldsExact.ptsTo_discarded addr bs hlen

private theorem rwSliceHeap_matches {m : Memory} {addr : BitVec 64} {len : Nat}
    (hw : WritableRange m addr len) :
    (rwSliceHeap addr (m.readBytes addr len)).Matches m := by
  refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
  dsimp only [rwSliceHeap] at hc
  split at hc
  · rename_i hlt
    injection hc with hceq; subst hceq
    have hlt' : (a - addr).toNat < len := by rwa [readBytes_length] at hlt
    obtain ⟨hp, hnlf⟩ := hw (a - addr).toNat hlt'
    rw [bv64_add_sub_toNat] at hp hnlf
    have hget := readBytes_getElem m len addr (a - addr).toNat hlt'
    rw [bv64_add_sub_toNat] at hget
    exact ⟨hget.symm, hp, hnlf⟩
  · cases hc

private theorem roSliceHeap_matches {m : Memory} {frozenDom : BitVec 64 → Bool}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hr : ReadableBytes m frozenDom addr bs) :
    (roSliceHeap addr bs).Matches m := by
  refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
  dsimp only [roSliceHeap] at hc
  split at hc
  · rename_i hlt
    injection hc with hceq; subst hceq
    obtain ⟨hp, _, hnlf, hb⟩ := hr (a - addr).toNat hlt
    rw [bv64_add_sub_toNat] at hp hnlf hb
    exact ⟨hb, hp, hnlf⟩
  · cases hc

private theorem rwSliceHeap_phys_some_iff {addr : BitVec 64} {bs : List (BitVec 8)}
    {a : BitVec 64} {c : GroundCell} :
    (rwSliceHeap addr bs).phys a = some c →
    inRange addr bs.length a ∧ ∃ b, c = .rw b := by
  intro hc
  dsimp only [rwSliceHeap] at hc
  split at hc
  · rename_i hlt
    injection hc with hceq
    exact ⟨hlt, _, hceq.symm⟩
  · cases hc

private theorem rwSliceHeap_readBytes_phys_some_iff {m : Memory} {addr : BitVec 64} {len : Nat}
    {a : BitVec 64} {c : GroundCell}
    (hc : (rwSliceHeap addr (m.readBytes addr len)).phys a = some c) :
    inRange addr len a ∧ ∃ b, c = .rw b := by
  obtain ⟨hr, hb⟩ := rwSliceHeap_phys_some_iff hc
  rw [readBytes_length] at hr
  exact ⟨hr, hb⟩

private theorem rwSliceHeap_readBytes_phys_none_of_not_inRange {m : Memory} {addr : BitVec 64}
    {len : Nat} {a : BitVec 64} (hn : ¬ inRange addr len a) :
    (rwSliceHeap addr (m.readBytes addr len)).phys a = none := by
  dsimp only [rwSliceHeap]
  split
  · rename_i hlt
    rw [readBytes_length] at hlt
    exact False.elim (hn hlt)
  · rfl

private theorem roSliceHeap_phys_some_iff {addr : BitVec 64} {bs : List (BitVec 8)}
    {a : BitVec 64} {c : GroundCell} :
    (roSliceHeap addr bs).phys a = some c →
    inRange addr bs.length a ∧ ∃ b, c = .ro b := by
  intro hc
  dsimp only [roSliceHeap] at hc
  split at hc
  · rename_i hlt
    injection hc with hceq
    exact ⟨hlt, _, hceq.symm⟩
  · cases hc

/-- Any two ghost-free `GroundHeap`s matching the same `m : Memory` with only `.rw`/`.ro` cells
    are `GroundHeap.Disjoint` whenever no `.rw` cell of either collides with any cell of the other
    (`.ro`/`.ro` overlaps automatically agree on byte contents from `m.read8`). -/
private theorem groundHeap_disjoint_of_matches_phys
    {h1 h2 : GroundHeap} {m : Memory}
    (hm1 : h1.Matches m) (hm2 : h2.Matches m)
    (ha1 : ∀ γ, h1.auth γ = none) (hf1 : ∀ γ k, h1.frag γ k = none)
    (ha2 : ∀ γ, h2.auth γ = none) (_hf2 : ∀ γ k, h2.frag γ k = none)
    (honly1 : ∀ a c, h1.phys a = some c → (∃ b, c = .rw b) ∨ (∃ b, c = .ro b))
    (honly2 : ∀ a c, h2.phys a = some c → (∃ b, c = .rw b) ∨ (∃ b, c = .ro b))
    (hrw1 : ∀ a b, h1.phys a = some (.rw b) → h2.phys a = none)
    (hrw2 : ∀ a b, h2.phys a = some (.rw b) → h1.phys a = none) :
    h1.Disjoint h2 := by
  refine ⟨fun a => ?_, fun γ => Or.inl (ha1 γ), fun γ k => Or.inl (hf1 γ k),
    fun γ _ k _ h => ?_⟩
  · cases h1a : h1.phys a with
    | none => exact Or.inl rfl
    | some c1 =>
      cases h2a : h2.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c2 =>
        rcases honly1 a c1 h1a with ⟨b1, rfl⟩ | ⟨b1, rfl⟩
        · have := hrw1 a b1 h1a; rw [h2a] at this; cases this
        · rcases honly2 a c2 h2a with ⟨b2, rfl⟩ | ⟨b2, rfl⟩
          · have := hrw2 a b2 h2a; rw [h1a] at this; cases this
          · have hb1 : m.read8 a = b1 := (hm1.1 a (.ro b1) h1a).1
            have hb2 : m.read8 a = b2 := (hm2.1 a (.ro b2) h2a).1
            have hbeq : b1 = b2 := hb1.symm.trans hb2
            subst hbeq
            exact Or.inr (Or.inr ⟨b1, rfl, rfl⟩)
  · rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha1] at ha; cases ha
    · rw [ha2] at ha; cases ha

private theorem groundHeap_union_phys_some {h1 h2 : GroundHeap} {a : BitVec 64} {c : GroundCell}
    (hc : (h1.union h2).phys a = some c) :
    h1.phys a = some c ∨ h2.phys a = some c := by
  dsimp only [GroundHeap.union] at hc
  cases h1a : h1.phys a with
  | some c1 => rw [h1a] at hc; exact Or.inl hc
  | none => rw [h1a] at hc; exact Or.inr hc

private theorem groundHeap_union_auth_none {h1 h2 : GroundHeap}
    (h1a : ∀ γ, h1.auth γ = none) (h2a : ∀ γ, h2.auth γ = none) :
    ∀ γ, (h1.union h2).auth γ = none := fun γ => by
  dsimp only [GroundHeap.union]; rw [h1a γ, h2a γ]

private theorem groundHeap_union_frag_none {h1 h2 : GroundHeap}
    (h1f : ∀ γ k, h1.frag γ k = none) (h2f : ∀ γ k, h2.frag γ k = none) :
    ∀ γ k, (h1.union h2).frag γ k = none := fun γ k => by
  dsimp only [GroundHeap.union]; rw [h1f γ k, h2f γ k]

/-- Convenience combinator: merge two `roSliceHeap`-like read-only heaps matching `m` with zero
    disjointness side conditions. -/
private theorem ro_union_disjoint {h1 h2 : GroundHeap} {m : Memory}
    (hm1 : h1.Matches m) (hm2 : h2.Matches m)
    (ha1 : ∀ γ, h1.auth γ = none) (hf1 : ∀ γ k, h1.frag γ k = none)
    (ha2 : ∀ γ, h2.auth γ = none) (hf2 : ∀ γ k, h2.frag γ k = none)
    (hro1 : ∀ a c, h1.phys a = some c → ∃ b, c = .ro b)
    (hro2 : ∀ a c, h2.phys a = some c → ∃ b, c = .ro b) :
    h1.Disjoint h2 :=
  groundHeap_disjoint_of_matches_phys hm1 hm2 ha1 hf1 ha2 hf2
    (fun a c hc => Or.inr (hro1 a c hc))
    (fun a c hc => Or.inr (hro2 a c hc))
    (fun a b hc => by rcases hro1 a (.rw b) hc with ⟨_, h⟩; cases h)
    (fun a b hc => by rcases hro2 a (.rw b) hc with ⟨_, h⟩; cases h)

/-- If `m1` and `m2` agree on `perm`, `vmMeta`, and `read8` at a mapped address `a`, their raw
    cells `m1.cells a` and `m2.cells a` are equal. -/
private theorem cells_eq_of_mapped_perm_meta_read8 {m1 m2 : Memory} {a : BitVec 64}
    (hmap : (m1.perm a).mapped = true)
    (hperm : m2.perm a = m1.perm a)
    (hmeta : m2.vmMeta a = m1.vmMeta a)
    (hread : m2.read8 a = m1.read8 a) :
    m2.cells a = m1.cells a := by
  simp only [Mem.perm, Mem.vmMeta, Mem.read8, Option.mapped] at hmap hperm hmeta hread
  cases hc1 : m1.cells a with
  | none => rw [hc1] at hmap; cases hmap
  | some cb1 =>
    rcases cb1 with ⟨_ | ⟨p1, v1⟩, b1⟩
    · rw [hc1] at hmap; cases hmap
    · cases hc2 : m2.cells a with
      | none => rw [hc1, hc2] at hperm; cases hperm
      | some cb2 =>
        rcases cb2 with ⟨_ | ⟨p2, v2⟩, b2⟩
        · rw [hc1, hc2] at hperm; cases hperm
        · rw [hc1, hc2] at hperm hmeta hread
          injection hperm with hp
          injection hmeta with hv
          subst hp hv hread
          rfl

/-- Extract `sf.mem.readBytes addr bs.length = bs` from `GroundHoldsAt sf_sub h_post (ptsTo addr .full bs)`. -/
private theorem readBytes_of_ptsTo_full
    {keepDom wDom : BitVec 64 → Prop} {s0 sf sf_sub : State} {h_post : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom wDom s0 sf sf_sub)
    (hm_post : h_post.Matches sf_sub.mem)
    (hp : GroundHoldsAt sf_sub h_post (ptsTo addr .full bs)) :
    sf.mem.readBytes addr bs.length = bs := by
  have hp' : GroundHoldsAt sf_sub h_post (ptsTo addr .full bs ∗ emp) :=
    hp.entails (Entails.of_eq (sepConj_emp _).symm)
  obtain ⟨hlen, h2, hd, hsub, _⟩ := GroundHoldsAt.peel_ptsTo_full hp'
  have hm1 : (rwSliceHeap addr bs).Matches sf_sub.mem :=
    GroundHeap.matches_union_left hd (GroundHeap.sub_matches hsub hm_post)
  apply readBytes_eq_of_read8
  intro i hi
  have hi64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
  have hphys : (rwSliceHeap addr bs).phys (addr + BitVec.ofNat 64 i) = some (.rw (bs[i]'hi)) := by
    dsimp only [rwSliceHeap]
    have hsub_i : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := bv64_add_ofNat_sub addr hi64
    simp only [hsub_i, hi, ↓reduceDIte]
  have hcell := hm1.1 (addr + BitVec.ofNat 64 i) (.rw (bs[i]'hi)) hphys
  have hkeep : keepDom (addr + BitVec.ofNat 64 i) := by
    have hm1' : (rwSliceHeap addr bs).Matches (maskMem sf.mem keepDom) := by
      rwa [hrel.sub_eq] at hm1
    exact groundHeap_phys_dom_of_matches_maskMem hm1' hphys
  rw [hrel.mem_read8_in hkeep]
  exact hcell.1

/-- Prove `sf.mem.cells a = s0.mem.cells a` on a read-only `.discarded` input slice preserved in
    the postcondition `GroundHoldsAt sf_sub h_post (ptsTo addr .discarded bs)`. -/
private theorem cells_eq_of_ptsTo_discarded
    {keepDom wDom : BitVec 64 → Prop} {frozenDom : BitVec 64 → Bool}
    {s0 sf sf_sub : State} {h_post : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom wDom s0 sf sf_sub)
    (hread : ReadableBytes s0.mem frozenDom addr bs)
    (hp : GroundHoldsAt sf_sub h_post (ptsTo addr .discarded bs))
    {a : BitVec 64} (ha : inRange addr bs.length a) :
    sf.mem.cells a = s0.mem.cells a := by
  obtain ⟨_, hpts⟩ := GroundHoldsAt.ptsTo_discarded_sound hp
  let i := (a - addr).toNat
  have hi : i < bs.length := ha
  have hai : addr + BitVec.ofNat 64 i = a := bv64_add_sub_toNat addr a
  obtain ⟨hr0, _, hnlf0, hb0⟩ := hread i hi
  obtain ⟨hrf_sub, _, hbf_sub⟩ := hpts i hi
  rw [hai] at hr0 hnlf0 hb0 hrf_sub hbf_sub
  have hkeep : keepDom a := by
    have hrf_mask : ((maskMem sf.mem keepDom).perm a).r = true := by
      rwa [hrel.sub_eq] at hrf_sub
    exact dom_of_maskMem_perm_r hrf_mask
  have hread_eq : sf.mem.read8 a = s0.mem.read8 a := by
    rw [hrel.mem_read8_in hkeep, hbf_sub, hb0]
  have hmap : (s0.mem.perm a).mapped = true := by
    cases hp0 : s0.mem.perm a with
    | none => rw [hp0] at hr0; cases hr0
    | some _ => rfl
  exact cells_eq_of_mapped_perm_meta_read8 hmap (hrel.mem_perm a)
    (hrel.vmMeta_eq_of_not_lazyFree hnlf0) hread_eq

/-- Convert `ptsTo (sp - cap) .full stackBs` (`stackBs.length = cap`) into `|==> StackBelow sp cap`. -/
private theorem ptsTo_stack_bupd_stackBelow {sp : BitVec 64} {cap : Nat}
    {stackBs : List (BitVec 8)} (hsp_ge : cap ≤ sp.toNat) (hlen : stackBs.length = cap) :
    ptsTo (sp - BitVec.ofNat 64 cap) .full stackBs ⊢ |==> StackBelow sp cap := by
  unfold StackBelow
  refine Entails.trans (ptsTo_uninit_of_full (sp - BitVec.ofNat 64 cap) stackBs) ?_
  rw [hlen]
  exact bupd_mono (pure_sepConj_intro_left hsp_ge Entails.rfl)

/-- Helper to combine `hctx` (for any memory agreeing on `frozenDom`) onto `maskMem`. -/
private theorem hctx_on_maskMem {s0 : State} {frozenDom : BitVec 64 → Bool}
    {preDom : BitVec 64 → Prop} {ctx : SepProp}
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx) :
    memPool (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) frozenDom ⊢ |==> ctx :=
  hctx _ (fun _ ha => maskMem_cells_of_mem (Or.inl ha))

/-- Lift `h_pre.Matches s0.mem` to `h_pre.Matches (maskMem s0.mem (frozenDom ∨ (rawPreDom ∧ ¬frozenDom)))`
    whenever every physical cell of `h_pre` lies in `rawPreDom`. -/
private theorem matches_maskMem_of_rawPreDom {h_pre : GroundHeap} {m : Memory}
    {frozenDom : BitVec 64 → Bool} {rawPreDom : BitVec 64 → Prop}
    (hm : h_pre.Matches m)
    (hdom : ∀ a c, h_pre.phys a = some c → rawPreDom a) :
    h_pre.Matches (maskMem m (fun a => frozenDom a = true ∨ (rawPreDom a ∧ frozenDom a = false))) := by
  refine groundHeap_matches_maskMem_of_dom hm fun a c hc => ?_
  cases hfa : frozenDom a with
  | true => exact Or.inl rfl
  | false => exact Or.inr ⟨hdom a c hc, rfl⟩

/-- Assemble `Stage1HookPost` from a `MaskedPostRel`, tightened `mem_outside`, and proof that
    every address in `w` is initially `Perm.rw` and non-`lazyFree`. -/
private theorem mkStage1HookPost
    {keepDom wBridge w : BitVec 64 → Prop} {s0 sf sf_sub : State}
    (hrel : MaskedPostRel keepDom wBridge s0 sf sf_sub)
    (hsf_run : sf.status = .Running)
    (hsf_pc : sf.pc = s0.readReg64 Reg.x30)
    (hsf_tp : sf.tpidrEl0 = s0.tpidrEl0)
    (hcs : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hva_sf : UserVaMappedMem sf.mem)
    (hsig_sf : SigStateInvState sf)
    (hmem_out : ∀ a, ¬ w a → sf.mem.cells a = s0.mem.cells a)
    (hw_rw : ∀ a, w a → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false) :
    Stage1HookPost w s0 sf where
  status_eq := hsf_run
  pc_eq := hsf_pc
  os_eq := hrel.os_eq
  tpidrEl0_eq := hsf_tp
  excl_suffix := hrel.excl_suffix
  calleeSaved := hcs
  userVaMapped := hva_sf
  sigStateInv := hsig_sf
  mem_outside := hmem_out
  mem_perm := hrel.mem_perm
  mem_anon := hrel.mem_anon
  mem_lazyFree a := by
    by_cases hw : w a
    · have h0 := (hw_rw a hw).2
      rw [hrel.mem_nlf a h0, h0]
    · simp only [Mem.isLazyFree, hmem_out a hw]
  keepsFrozen a hfrz := by
    have hnw : ¬ w a := fun hw => by
      have hp := (hw_rw a hw).1
      unfold Mem.Frozen at hfrz
      rw [hp] at hfrz
      cases hfrz
    have hcell := hmem_out a hnw
    exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell], by simp [Mem.vmMeta, hcell]⟩

/-! ## 4. Hook 1: `StaticSecret::diffie_hellman` (`stackNeed = 1808`) -/

/-- Writable address footprint of `StaticSecret::diffie_hellman`:
    `stack [sp - 1808, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def x25519DhWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Prop :=
  stackRange sp 1808 a ∨ inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `x25519_dalek::x25519::StaticSecret::diffie_hellman` (`stackNeed = 1808`).
    Allows arbitrary aliasing/overlap between `skPtr` and `pkPtr` and works for inputs/outputs
    on stack, `.data`/`.rodata`, or `mmap` heap allocations. -/
theorem hook_x25519_dh_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {skPtr pkPtr sretPtr : BitVec 64} {skBs pkBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr x25519DiffieHellmanSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 1808 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = skPtr)
    (hx1 : s0.readReg64 Reg.x1 = pkPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hsk_len : skBs.length = 32)
    (hpk_len : pkBs.length = 32)
    (hsk_bnd : skPtr.toNat + 32 ≤ 2 ^ 64)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1808#64) 1808)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hsk_rd : ReadableBytes s0.mem frozenDom skPtr skBs)
    (hpk_rd : ReadableBytes s0.mem frozenDom pkPtr pkBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 1808 a → ¬ inRange sretPtr 32 a)
    (hdisj_w_sk : ∀ a, x25519DhWritableDom s0.sp sretPtr a → ¬ inRange skPtr 32 a)
    (hdisj_w_pk : ∀ a, x25519DhWritableDom s0.sp sretPtr a → ¬ inRange pkPtr 32 a)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hpl : Curve25519Placement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> Curve25519LoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (x25519DhWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519 skBs pkBs) s0 := by
  let stackBase : BitVec 64 := s0.sp - 1808#64
  let stackBs : List (BitVec 8) := s0.mem.readBytes stackBase 1808
  let sretBs : List (BitVec 8) := s0.mem.readBytes sretPtr 32
  let hStack : GroundHeap := rwSliceHeap stackBase stackBs
  let hSret : GroundHeap := rwSliceHeap sretPtr sretBs
  let hSk : GroundHeap := roSliceHeap skPtr skBs
  let hPk : GroundHeap := roSliceHeap pkPtr pkBs
  have hmStack : hStack.Matches s0.mem := rwSliceHeap_matches hstack_rw
  have hmSret : hSret.Matches s0.mem := rwSliceHeap_matches hsret_rw
  have hmSk : hSk.Matches s0.mem := roSliceHeap_matches hsk_rd
  have hmPk : hPk.Matches s0.mem := roSliceHeap_matches hpk_rd
  have hStack_len : stackBs.length = 1808 := readBytes_length s0.mem 1808 stackBase
  have hSret_len : sretBs.length = 32 := readBytes_length s0.mem 32 sretPtr
  have hd_w : hStack.Disjoint hSret :=
    groundHeap_disjoint_of_matches_phys hmStack hmSret
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun a _ hc =>
        rwSliceHeap_readBytes_phys_none_of_not_inRange
          (hdisj_stack_sret a (rwSliceHeap_readBytes_phys_some_iff hc).1))
      (fun a _ hc =>
        rwSliceHeap_readBytes_phys_none_of_not_inRange
          (fun hst => hdisj_stack_sret a hst (rwSliceHeap_readBytes_phys_some_iff hc).1))
  let hW : GroundHeap := hStack.union hSret
  have hmW : hW.Matches s0.mem := GroundHeap.union_matches hd_w hmStack hmSret
  have hd_r : hSk.Disjoint hPk :=
    ro_union_disjoint hmSk hmPk
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
  let hR : GroundHeap := hSk.union hPk
  have hmR : hR.Matches s0.mem := GroundHeap.union_matches hd_r hmSk hmPk
  have hW_dom : ∀ a c, hW.phys a = some c → x25519DhWritableDom s0.sp sretPtr a ∧ ∃ b, c = .rw b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h1
      exact ⟨Or.inl hr, hb⟩
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h2
      exact ⟨Or.inr hr, hb⟩
  have hR_dom : ∀ a c, hR.phys a = some c →
      (inRange skPtr 32 a ∨ inRange pkPtr 32 a) ∧ ∃ b, c = .ro b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h1
      exact ⟨Or.inl (hsk_len ▸ hr), hb⟩
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h2
      exact ⟨Or.inr (hpk_len ▸ hr), hb⟩
  have hd_wr : hW.Disjoint hR :=
    groundHeap_disjoint_of_matches_phys hmW hmR
      (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))
      (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))
      (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))
      (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))
      (fun a c hc => Or.inl (hW_dom a c hc).2)
      (fun a c hc => Or.inr (hR_dom a c hc).2)
      (fun a b hc => by
        have hw := (hW_dom a (.rw b) hc).1
        cases hRa : hR.phys a with
        | none => rfl
        | some c =>
          rcases (hR_dom a c hRa).1 with h1 | h2
          · exact False.elim (hdisj_w_sk a hw h1)
          · exact False.elim (hdisj_w_pk a hw h2))
      (fun a b hc => by rcases (hR_dom a (.rw b) hc).2 with ⟨_, h⟩; cases h)
  let hPre : GroundHeap := hW.union hR
  have hmPre0 : hPre.Matches s0.mem := GroundHeap.union_matches hd_wr hmW hmR
  let rawPreDom : BitVec 64 → Prop := fun a =>
    x25519DhWritableDom s0.sp sretPtr a ∨ inRange skPtr 32 a ∨ inRange pkPtr 32 a
  let preDom : BitVec 64 → Prop := fun a => rawPreDom a ∧ frozenDom a = false
  have hmPre : hPre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) :=
    matches_maskMem_of_rawPreDom hmPre0 fun a c hc => by
      rcases groundHeap_union_phys_some hc with hw | hr
      · exact Or.inl (hW_dom a c hw).1
      · exact Or.inr (hR_dom a c hr).1
  have hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false := by
    intro a ⟨hraw, hnf⟩
    rcases hraw with (hst | hsret) | (hsk | hpk)
    · have hp := (hstack_rw (a - stackBase).toNat hst).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have hp := (hsret_rw (a - sretPtr).toNat hsret).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have h1 := hsk_rd (a - skPtr).toNat (hsk_len.symm ▸ hsk)
      have hx := h1.2.1; rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
    · have h1 := hpk_rd (a - pkPtr).toNat (hpk_len.symm ▸ hpk)
      have hx := h1.2.1; rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
  let P_exact : SepProp :=
    (ptsTo stackBase .full stackBs ∗ ptsTo sretPtr .full sretBs) ∗
    (ptsTo skPtr .discarded skBs ∗ ptsTo pkPtr .discarded pkBs)
  have hpre_exact : GroundHoldsExact hPre P_exact :=
    GroundHoldsExact.sep hd_wr
      (GroundHoldsExact.sep hd_w
        (rwSliceHeap_holdsExact stackBase stackBs (by omega))
        (rwSliceHeap_holdsExact sretPtr sretBs (by omega)))
      (GroundHoldsExact.sep hd_r
        (roSliceHeap_holdsExact skPtr skBs (by omega))
        (roSliceHeap_holdsExact pkPtr pkBs (by omega)))
  let spec : AbiSpec := x25519Rfc7748DhCallSpec 1808 skPtr pkPtr sretPtr .discarded .discarded skBs pkBs
  have hbupd :
      (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp 1808 ∗ spec.pre (MachineRegs.ofState s0)) := by
    dsimp only [P_exact, spec, x25519Rfc7748DhCallSpec]
    have hstep1 :
        (ptsTo stackBase .full stackBs ∗ ptsTo sretPtr .full sretBs) ⊢
          |==> (StackBelow s0.sp 1808 ∗ ptsToUninit sretPtr 32) := by
      refine Entails.trans (sepConj_mono
        (ptsTo_stack_bupd_stackBelow hsp_ge hStack_len)
        (by simpa [hSret_len] using ptsTo_uninit_of_full sretPtr sretBs)) ?_
      exact bupd_sepConj _ _
    have hpure :
        (MachineRegs.ofState s0).x0 = skPtr ∧ (MachineRegs.ofState s0).x1 = pkPtr ∧
        (MachineRegs.ofState s0).x8 = sretPtr ∧ skBs.length = 32 ∧ pkBs.length = 32 ∧
        skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨hx0, hx1, hx8, hsk_len, hpk_len, hsk_bnd, hpk_bnd, hsret_bnd⟩
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono_left _ hstep1) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hpure Entails.rfl))
    exact Entails.of_eq (by ac_rfl)
  have hcall : AbiCallOk (fun _ => False) (pl.symAddr x25519DiffieHellmanSym)
      (Curve25519LoadedCtx pl) spec .sysv :=
    (curve25519_holds hpl).x25519_dh_ok (Nat.le_refl 1808)
      skPtr pkPtr sretPtr .discarded .discarded skBs pkBs Entails.rfl
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, x25519Rfc7748DhCallSpec]; infer_instance
  have hreach :=
    abiCallOk_stepReaches_nosvc_exact
      (s0 := s0) (entryPc := pl.symAddr x25519DiffieHellmanSym) (cap := 1808)
      (frozenDom := frozenDom) (preDom := preDom) (writableDom := preDom)
      (ctx := Curve25519LoadedCtx pl) (P_exact := P_exact) (spec := spec) (h_pre := hPre)
      hrun hpc hsp16 (Nat.le_refl 1808) hva hsig hfrozen hpre_nx (fun _ hp _ => hp)
      hns_svc (hctx_on_maskMem hctx) hmPre hpre_exact hbupd hcall
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, hva_sf, hsig_sf, hm_post, hpost_at⟩
  have hpost_spec : GroundHoldsAt { sf with mem := maskMem sf.mem (fun a => frozenDom a = true ∨ preDom a) }
      h_post (ptsTo skPtr .discarded skBs ∗ ptsTo pkPtr .discarded pkBs ∗
        ptsTo sretPtr .full (CryptoGames.RFC7748.x25519 skBs pkBs)) :=
    hpost_at.entails (sepConj_elim_right _ _)
  have hsk_post := hpost_spec.entails (sepConj_elim_left _ _)
  have hpk_post := hpost_spec.entails (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hsret_post := hpost_spec.entails (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hmem_out : ∀ a, ¬ x25519DhWritableDom s0.sp sretPtr a → sf.mem.cells a = s0.mem.cells a := by
    intro a hnw
    by_cases hp : preDom a
    · rcases hp.1 with hw | hsk | hpk
      · exact False.elim (hnw hw)
      · exact cells_eq_of_ptsTo_discarded hrel hsk_rd hsk_post (hsk_len.symm ▸ hsk)
      · exact cells_eq_of_ptsTo_discarded hrel hpk_rd hpk_post (hpk_len.symm ▸ hpk)
    · exact hrel.mem_outside a hp
  have hsret_len_out : (CryptoGames.RFC7748.x25519 skBs pkBs).length = 32 := by
    simp [CryptoGames.RFC7748.x25519, VerifiedLibraries.Common.natToLeBytes]
  have hsret_rb : sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519 skBs pkBs := by
    simpa only [hsret_len_out] using readBytes_of_ptsTo_full hrel hm_post hsret_post
  have hw_rw : ∀ a, x25519DhWritableDom s0.sp sretPtr a →
      s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false := fun a hw => by
    rcases hw with hst | hsret
    · have h := hstack_rw (a - stackBase).toNat hst; rwa [bv64_add_sub_toNat] at h
    · have h := hsret_rw (a - sretPtr).toNat hsret; rwa [bv64_add_sub_toNat] at h
  exact ⟨mkStage1HookPost hrel hsf_run hsf_pc hsf_tp hcs hva_sf hsig_sf hmem_out hw_rw, hsret_rb⟩

/-! ## 5. Hook 2: `PrivateKey::derive_public_key_bytes` (`stackNeed = 1920`) -/

/-- Writable address footprint of `PrivateKey::derive_public_key_bytes`:
    `stack [sp - 1920, sp) ∪ [sretPtr, sretPtr + 32)`. -/
@[expose] def derivePkWritableDom (sp sretPtr : BitVec 64) (a : BitVec 64) : Prop :=
  stackRange sp 1920 a ∨ inRange sretPtr 32 a

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libsignal_core::curve::curve25519::PrivateKey::derive_public_key_bytes` (`stackNeed = 1920`). -/
theorem hook_derive_pk_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {skPtr sretPtr : BitVec 64} {skBs : List (BitVec 8)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr derivePublicKeyBytesSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 1920 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = skPtr)
    (hx8 : s0.readReg64 Reg.x8 = sretPtr)
    (hsk_len : skBs.length = 32)
    (hsk_bnd : skPtr.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 1920#64) 1920)
    (hsret_rw : WritableRange s0.mem sretPtr 32)
    (hsk_rd : ReadableBytes s0.mem frozenDom skPtr skBs)
    (hdisj_stack_sret : ∀ a, stackRange s0.sp 1920 a → ¬ inRange sretPtr 32 a)
    (hdisj_w_sk : ∀ a, derivePkWritableDom s0.sp sretPtr a → ¬ inRange skPtr 32 a)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hpl : Curve25519Placement pl)
    (hplExtra : ProtocolPlacementExtra pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> (Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl)) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (derivePkWritableDom s0.sp sretPtr) s0 sf ∧
      sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519Pubkey skBs) s0 := by
  let stackBase : BitVec 64 := s0.sp - 1920#64
  let stackBs : List (BitVec 8) := s0.mem.readBytes stackBase 1920
  let sretBs : List (BitVec 8) := s0.mem.readBytes sretPtr 32
  let hStack : GroundHeap := rwSliceHeap stackBase stackBs
  let hSret : GroundHeap := rwSliceHeap sretPtr sretBs
  let hSk : GroundHeap := roSliceHeap skPtr skBs
  have hmStack : hStack.Matches s0.mem := rwSliceHeap_matches hstack_rw
  have hmSret : hSret.Matches s0.mem := rwSliceHeap_matches hsret_rw
  have hmSk : hSk.Matches s0.mem := roSliceHeap_matches hsk_rd
  have hStack_len : stackBs.length = 1920 := readBytes_length s0.mem 1920 stackBase
  have hSret_len : sretBs.length = 32 := readBytes_length s0.mem 32 sretPtr
  have hd_w : hStack.Disjoint hSret :=
    groundHeap_disjoint_of_matches_phys hmStack hmSret
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun a _ hc =>
        rwSliceHeap_readBytes_phys_none_of_not_inRange
          (hdisj_stack_sret a (rwSliceHeap_readBytes_phys_some_iff hc).1))
      (fun a _ hc =>
        rwSliceHeap_readBytes_phys_none_of_not_inRange
          (fun hst => hdisj_stack_sret a hst (rwSliceHeap_readBytes_phys_some_iff hc).1))
  let hW : GroundHeap := hStack.union hSret
  have hmW : hW.Matches s0.mem := GroundHeap.union_matches hd_w hmStack hmSret
  have hW_dom : ∀ a c, hW.phys a = some c → derivePkWritableDom s0.sp sretPtr a ∧ ∃ b, c = .rw b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h1
      exact ⟨Or.inl hr, hb⟩
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h2
      exact ⟨Or.inr hr, hb⟩
  have hd_wr : hW.Disjoint hSk :=
    groundHeap_disjoint_of_matches_phys hmW hmSk
      (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))
      (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ => rfl) (fun _ _ => rfl)
      (fun a c hc => Or.inl (hW_dom a c hc).2)
      (fun a c hc => Or.inr (roSliceHeap_phys_some_iff hc).2)
      (fun a b hc => by
        have hw := (hW_dom a (.rw b) hc).1
        cases hSka : hSk.phys a with
        | none => rfl
        | some c =>
          have hr := hsk_len ▸ (roSliceHeap_phys_some_iff hSka).1
          exact False.elim (hdisj_w_sk a hw hr))
      (fun a b hc => by rcases (roSliceHeap_phys_some_iff hc).2 with ⟨_, h⟩; cases h)
  let hPre : GroundHeap := hW.union hSk
  have hmPre0 : hPre.Matches s0.mem := GroundHeap.union_matches hd_wr hmW hmSk
  let rawPreDom : BitVec 64 → Prop := fun a =>
    derivePkWritableDom s0.sp sretPtr a ∨ inRange skPtr 32 a
  let preDom : BitVec 64 → Prop := fun a => rawPreDom a ∧ frozenDom a = false
  have hmPre : hPre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) :=
    matches_maskMem_of_rawPreDom hmPre0 fun a c hc => by
      rcases groundHeap_union_phys_some hc with hw | hr
      · exact Or.inl (hW_dom a c hw).1
      · exact Or.inr (hsk_len ▸ (roSliceHeap_phys_some_iff hr).1)
  have hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false := by
    intro a ⟨hraw, hnf⟩
    rcases hraw with (hst | hsret) | hsk
    · have hp := (hstack_rw (a - stackBase).toNat hst).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have hp := (hsret_rw (a - sretPtr).toNat hsret).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have h1 := hsk_rd (a - skPtr).toNat (hsk_len.symm ▸ hsk)
      have hx := h1.2.1; rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
  let P_exact : SepProp :=
    (ptsTo stackBase .full stackBs ∗ ptsTo sretPtr .full sretBs) ∗
    ptsTo skPtr .discarded skBs
  have hpre_exact : GroundHoldsExact hPre P_exact :=
    GroundHoldsExact.sep hd_wr
      (GroundHoldsExact.sep hd_w
        (rwSliceHeap_holdsExact stackBase stackBs (by omega))
        (rwSliceHeap_holdsExact sretPtr sretBs (by omega)))
      (roSliceHeap_holdsExact skPtr skBs (by omega))
  let spec : AbiSpec := x25519PublicFromStaticCallSpec sretPtr skPtr .discarded skBs 1920
  have hbupd :
      (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp 1920 ∗ spec.pre (MachineRegs.ofState s0)) := by
    dsimp only [P_exact, spec, x25519PublicFromStaticCallSpec]
    have hstep1 :
        (ptsTo stackBase .full stackBs ∗ ptsTo sretPtr .full sretBs) ⊢
          |==> (StackBelow s0.sp 1920 ∗ ptsToUninit sretPtr 32) := by
      refine Entails.trans (sepConj_mono
        (ptsTo_stack_bupd_stackBelow hsp_ge hStack_len)
        (by simpa [hSret_len] using ptsTo_uninit_of_full sretPtr sretBs)) ?_
      exact bupd_sepConj _ _
    have hpure :
        (MachineRegs.ofState s0).x8 = sretPtr ∧ (MachineRegs.ofState s0).x0 = skPtr ∧
        skBs.length = 32 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨hx8, hx0, hsk_len, hsret_bnd, hsk_bnd⟩
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono_left _ hstep1) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hpure Entails.rfl))
    exact Entails.of_eq (by ac_rfl)
  let ctx : SepProp := Curve25519LoadedCtx pl ∗ ProtocolExtraCtx pl
  have hpk0 :=
    ((curve25519_holds hpl).montgomery (onExit := fun _ => False) (ctx := ctx)
      (sepConj_elim_left _ _)).sym_x25519_pk_from_static_ok sretPtr skPtr .discarded skBs
  have hpk : AbiCallOk (fun _ => False) (pl.symAddr x25519PublicFromStaticSym) ctx spec .sysv := by
    refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr .discarded skBs)
      (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk0
    dsimp only [x25519PublicKeyFromSecretSpec, spec, x25519PublicFromStaticCallSpec]
    rw [x25519Pubkey_eq_edBasepoint skBs]
    exact Entails.rfl
  have hcall : AbiCallOk (fun _ => False) (pl.symAddr derivePublicKeyBytesSym) ctx spec .sysv :=
    derive_public_key_bytes_sym_ok spec
      (x25519PublicFromStaticCallSpec_frameX16 _ _ _ _ _)
      hplExtra (sepConj_elim_right _ _) hpk
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, x25519PublicFromStaticCallSpec]; infer_instance
  have hreach :=
    abiCallOk_stepReaches_nosvc_exact
      (s0 := s0) (entryPc := pl.symAddr derivePublicKeyBytesSym) (cap := 1920)
      (frozenDom := frozenDom) (preDom := preDom) (writableDom := preDom)
      (ctx := ctx) (P_exact := P_exact) (spec := spec) (h_pre := hPre)
      hrun hpc hsp16 (Nat.le_refl 1920) hva hsig hfrozen hpre_nx (fun _ hp _ => hp)
      hns_svc (hctx_on_maskMem hctx) hmPre hpre_exact hbupd hcall
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, hva_sf, hsig_sf, hm_post, hpost_at⟩
  have hpost_spec : GroundHoldsAt { sf with mem := maskMem sf.mem (fun a => frozenDom a = true ∨ preDom a) }
      h_post (ptsTo sretPtr .full (CryptoGames.RFC7748.x25519Pubkey skBs) ∗
        ptsTo skPtr .discarded skBs) :=
    hpost_at.entails (sepConj_elim_right _ _)
  have hsret_post := hpost_spec.entails (sepConj_elim_left _ _)
  have hsk_post := hpost_spec.entails (sepConj_elim_right _ _)
  have hmem_out : ∀ a, ¬ derivePkWritableDom s0.sp sretPtr a → sf.mem.cells a = s0.mem.cells a := by
    intro a hnw
    by_cases hp : preDom a
    · rcases hp.1 with hw | hsk
      · exact False.elim (hnw hw)
      · exact cells_eq_of_ptsTo_discarded hrel hsk_rd hsk_post (hsk_len.symm ▸ hsk)
    · exact hrel.mem_outside a hp
  have hsret_len_out : (CryptoGames.RFC7748.x25519Pubkey skBs).length = 32 := by
    simp [CryptoGames.RFC7748.x25519Pubkey, CryptoGames.RFC7748.x25519,
      VerifiedLibraries.Common.natToLeBytes]
  have hsret_rb : sf.mem.readBytes sretPtr 32 = CryptoGames.RFC7748.x25519Pubkey skBs := by
    simpa only [hsret_len_out] using readBytes_of_ptsTo_full hrel hm_post hsret_post
  have hw_rw : ∀ a, derivePkWritableDom s0.sp sretPtr a →
      s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false := fun a hw => by
    rcases hw with hst | hsret
    · have h := hstack_rw (a - stackBase).toNat hst; rwa [bv64_add_sub_toNat] at h
    · have h := hsret_rw (a - sretPtr).toNat hsret; rwa [bv64_add_sub_toNat] at h
  exact ⟨mkStage1HookPost hrel hsf_run hsf_pc hsf_tp hcs hva_sf hsig_sf hmem_out hw_rw, hsret_rb⟩

/-! ## 6. Hook 3: `PublicKey::verify_signature` (`stackNeed = 9472`, Zero `mallocng` Heap) -/

/-- Address of the 1-byte `sha2::sha512::sha3_hwcap::STORAGE` `.data` global. -/
@[expose] def sha512HwStorageAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsdxtPBhYKizk_4sha26sha51210sha3_hwcap7STORAGE_0Atom.id

/-- Minimal SVC-free leaf placement invariants required by `PublicKey::verify_signature`
    (`memcpy`, `memset`, `getauxval`, `___errno_location`, and `cpufeatures::aarch64::getauxval_hwcap`). -/
structure VerifySigLeafPlacement (pl : LinkPlacement) : Prop where
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_memset : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  sym_getauxval : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  ven_getauxval_errno : pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  sym_hwcap :
    pl.symAddr getauxvalHwcapSym =
      pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id := by decide
  ven_hwcap_getauxval :
    pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none := by decide

/-- Construct `VerifySigLeafPlacement pl` from `MuslRustLeavesPlacement pl` and `AesPlacement pl`. -/
theorem VerifySigLeafPlacement.ofMuslAes {pl : LinkPlacement}
    (hmusl : MuslRustLeavesPlacement pl) (haes : AesPlacement pl) :
    VerifySigLeafPlacement pl where
  sym_memcpy := hmusl.sym_memcpy
  sym_memset := hmusl.sym_memset
  sym_getauxval := hmusl.sym_getauxval
  sym_errno_alias := hmusl.sym_errno_alias
  ven_getauxval_errno := hmusl.ven_getauxval_errno
  sym_hwcap := haes.sym_hwcap
  ven_hwcap_getauxval := haes.ven_hwcap_getauxval

/-- Combined placement invariants for `PublicKey::verify_signature`. -/
structure VerifySigPlacement (pl : LinkPlacement) : Prop where
  curve25519 : Curve25519Placement pl := by exact {}
  proto : ProtocolPlacementCore pl := by exact {}
  compress512 : Compress512Placement pl := by exact {}
  leaf : VerifySigLeafPlacement pl := by exact {}

/-- Minimal SVC-free leaf code context (`5` code atoms) needed by `PublicKey::verify_signature`
    and its `sha2::sha512::compress512` / `cpufeatures::aarch64::getauxval_hwcap` callees.
    Deliberately excludes syscall-bearing `MuslRustLeavesCtx` atoms (`mmap`, `read`, `write`,
    `syscall_cp`, etc.) so `NoSvcInMem` holds on `frozenDom`. -/
@[expose] def VerifySigLeafCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl

instance instSepPersistentVerifySigLeafCtx (pl : LinkPlacement) :
    SepPersistent (VerifySigLeafCtx pl) := by
  unfold VerifySigLeafCtx; infer_instance

/-- Project `VerifySigLeafCtx pl` from `MuslRustLeavesCtx pl` and `getauxval_hwcapAtom`. -/
theorem verifySigLeafCtx_of_muslRustLeaves (pl : LinkPlacement) :
    (MuslRustLeavesCtx pl ∗
      CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl) ⊢
      VerifySigLeafCtx pl := by
  unfold VerifySigLeafCtx MuslRustLeavesCtx MuslAllocDepsCtx
  sep_cancel

/-- Minimal SVC-free loaded `.text`/`.rodata` context for `PublicKey::verify_signature`. -/
@[expose] def VerifySigLoadedCtx (pl : LinkPlacement) : SepProp :=
  Curve25519LoadedCtx pl ∗
  ProtocolCoreCtx pl ∗
  Compress512Ctx pl ∗
  VerifySigLeafCtx pl

instance instSepPersistentVerifySigLoadedCtx (pl : LinkPlacement) :
    SepPersistent (VerifySigLoadedCtx pl) := by
  unfold VerifySigLoadedCtx; infer_instance

/-- Writable address footprint of `PublicKey::verify_signature`:
    `stack [sp - 9472, sp) ∪ {sha512HwStorageAddr pl} ∪ [tpidrEl0 - 0xa4, tpidrEl0 - 0xa0)`. -/
@[expose] def verifySigWritableDom (pl : LinkPlacement) (sp tpidrEl0 : BitVec 64)
    (a : BitVec 64) : Prop :=
  stackRange sp 9472 a ∨ a = sha512HwStorageAddr pl ∨ inRange (tpidrEl0 - 0xa4#64) 4 a

/-- Build the `AbiCallOk` contract for `PublicKey::verify_signature` under `VerifySigLoadedCtx pl`
    with `heap _ _ := Sha512HwStorageInv pl ∗ hwcapInv` (zero `mallocng` heap!). -/
private theorem verify_sig_abiCallOk
    {pl : LinkPlacement}
    (hpl : VerifySigPlacement pl)
    (pkPtr msgPtr sigPtr auxvPtr : BitVec 64)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (pairs : List (BitVec 64 × BitVec 64))
    (hauxv_nz : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hauxv_bnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw_bit : (lookupAuxvFirst pairs 16#64 &&& 2228224#64) ≠ 0#64) :
    let hwcapInv : SepProp :=
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    let heap : Nat → Nat → SepProp := fun _ _ => Sha512HwStorageInv pl ∗ hwcapInv
    AbiCallOk (fun _ => False) (pl.symAddr publicKeyVerifySigSym) (VerifySigLoadedCtx pl)
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472) .sysv := by
  intro hwcapInv heap
  let ctx : SepProp := VerifySigLoadedCtx pl
  have hc25519_ctx : ctx ⊢ Curve25519LoadedCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hcore_ctx : ctx ⊢ ProtocolCoreCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hc512_ctx : ctx ⊢ Compress512Ctx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hleaf_ctx : ctx ⊢ VerifySigLeafCtx pl := by unfold ctx VerifySigLoadedCtx; sep_cancel
  have hmemcpy : ∀ dq srcBs, AbiCallOk (fun _ => False) (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs =>
      AbiCallOk.mono_ctx
        (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq srcBs hpl.leaf.sym_memcpy)
  have hmemset : AbiCallOk (fun _ => False) (pl.symAddr "memset") ctx memsetUninitSpec :=
    AbiCallOk.mono_ctx
      (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      (memset_uninit_sym_ok hpl.leaf.sym_memset)
  have hgetauxval : AbiCallOk (fun _ => False) (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) :=
    AbiCallOk.mono_ctx
      (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      (getauxval_sym_ok auxvPtr .discarded .discarded pairs
        hpl.leaf.sym_getauxval hpl.leaf.sym_errno_alias hpl.leaf.ven_getauxval_errno)
  have hhwcap_raw : AbiCallOk (fun _ => False) (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs) := by
    rw [hpl.leaf.sym_hwcap]
    exact getauxval_hwcap_atom_ok
      (Entails.trans hleaf_ctx (by unfold VerifySigLeafCtx; sep_cancel))
      hpl.leaf.ven_hwcap_getauxval hgetauxval
  have hhwcap : AbiCallOk (fun _ => False) (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec (lookupAuxvFirst pairs 16#64) 32 hwcapInv hwcapInv) := by
    refine AbiCallOk.conseq (Nat.le_refl 32) (fun _ => ?_) (fun _ _ => ?_) hhwcap_raw
    · dsimp only [hwcapCalleeSpec, getauxvalHwcapSpec, hwcapInv]
      exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_bnd⟩ Entails.rfl
    · dsimp only [hwcapCalleeSpec, getauxvalHwcapSpec, hwcapInv]
      exact Entails.rfl
  have hsha512 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk (fun _ => False) (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha512CompressSym) ctx
        (sha512CompressBlocksCallSpec 4096 (heap 0 0) stPtr blkPtr dqBlk st n bs) := by
    intro stPtr blkPtr dqBlk st n bs
    by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs =
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      have hc512_raw : AbiCallOk (fun _ => False)
          (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement.sha512CompressSym) ctx
          (compress512HwSpec pl 32 hwcapInv stPtr blkPtr dqBlk st bs n) := by
        change AbiCallOk (fun _ => False) (pl.symAddr compress512Sym) ctx _
        rw [hpl.compress512.sym_compress512]
        exact compress512_hw_atom_ok hpl.compress512 hc512_ctx hhw_bit hhwcap
          stPtr blkPtr dqBlk st bs n
      refine AbiCallOk.conseq (by decide : 256 + Nat.max 48 32 ≤ 4096)
        (fun rb => ?_) (fun _ _ => ?_) hc512_raw
      · dsimp only [sha512CompressBlocksCallSpec, compress512HwSpec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, heap]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ =>
          Entails.trans (pure_sepConj_intro_left
            (show rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n from
              ⟨hx0, hx1, hx2, hl⟩) Entails.rfl) (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512HwSpec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, heap]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
          1 ≤ n ∧ n < 2 ^ 57 ∧ bs.length = 128 * n ∧
          stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ heap 0 0 ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗
            ptsTo blkPtr dqBlk bs))
        (by sep_perm) (Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl))
  have hc25519 := curve25519_holds hpl.curve25519
  exact public_key_verify_sig_sym_ok (Rep := Ed51Rep) heap
    pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472
    (Nat.le_refl 9472) hpl.proto hcore_ctx hmemcpy hmemset hsha512
    (fun uPtr sretPtr dqU u sign =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dqU u sign hc25519_ctx))
    (fun ptPtr sretPtr dq pt P =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt P hc25519_ctx))
    (fun ptPtr sretPtr pt P =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.ed_neg_ok 2048 ptPtr sretPtr pt P hc25519_ctx))
    (fun inPtr sretPtr dq a =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx))
    (fun inPtr sretPtr a =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx))
    (fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b =>
      AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hc25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b
          hc25519_ctx hmemcpy))
    (AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (hc25519.subtle_black_box_u8_ok hc25519_ctx))

/-- `Arm64.State`-level `StepReaches Program.pureMem` hook transition rule for
    `libsignal_core::curve::PublicKey::verify_signature` (`stackNeed = 9472`, zero `mallocng` heap).
    `pkPtr` points to the 32-byte raw Curve25519 `PublicKey` (`PublicKeyAt` has no `0x05` prefix).
    All 5 readable inputs (`pkPtr`, `msgPtr`, `sigPtr`, `__libc + 8`, `auxvPtr`) may be `Perm.rw`,
    `Perm.ro`, or frozen `Perm.rx` and may freely alias/overlap one another or `frozenDom`; only
    disjointness against `verifySigWritableDom pl s0.sp s0.tpidrEl0` is required. -/
theorem hook_verify_sig_stepReaches
    {s0 : State} {pl : LinkPlacement} {frozenDom : BitVec 64 → Bool}
    {pkPtr msgPtr sigPtr auxvPtr : BitVec 64}
    {pk : PublicKey} {msgBs sigBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × BitVec 64)}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = pl.symAddr publicKeyVerifySigSym)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hsp_ge : 9472 ≤ s0.sp.toNat)
    (hx0 : s0.readReg64 Reg.x0 = pkPtr)
    (hx1 : s0.readReg64 Reg.x1 = msgPtr)
    (hx2 : s0.readReg64 Reg.x2 = BitVec.ofNat 64 msgBs.length)
    (hx3 : s0.readReg64 Reg.x3 = sigPtr)
    (hx4 : s0.readReg64 Reg.x4 = BitVec.ofNat 64 sigBs.length)
    (hpk_bnd : pkPtr.toNat + 32 ≤ 2 ^ 64)
    (hmsg_lt : msgBs.length < 2 ^ 61)
    (hsig_lt : sigBs.length < 2 ^ 61)
    (hmsg_bnd : msgPtr.toNat + msgBs.length ≤ 2 ^ 64)
    (hsig_bnd : sigPtr.toNat + sigBs.length ≤ 2 ^ 64)
    (hauxv_nz : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hauxv_bnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw_bit : (lookupAuxvFirst pairs 16#64 &&& 2228224#64) ≠ 0#64)
    (hstack_rw : WritableRange s0.mem (s0.sp - 9472#64) 9472)
    (hstorage_rw : WritableRange s0.mem (sha512HwStorageAddr pl) 1)
    (hstorage_val : s0.mem.read8 (sha512HwStorageAddr pl) = 0xff#8 ∨
      s0.mem.read8 (sha512HwStorageAddr pl) = 1#8)
    (herrno_rw : WritableRange s0.mem (s0.tpidrEl0 - 0xa4#64) 4)
    (hpk_rd : ReadableBytes s0.mem frozenDom pkPtr pk.bytes.toList)
    (hmsg_rd : ReadableBytes s0.mem frozenDom msgPtr msgBs)
    (hsig_rd : ReadableBytes s0.mem frozenDom sigPtr sigBs)
    (hlibc_rd : ReadableBytes s0.mem frozenDom (pl.symAddr "__libc" + 8#64) (Arm64.leBytes64 auxvPtr))
    (hauxv_rd : ReadableBytes s0.mem frozenDom auxvPtr (encodeAuxvPairs pairs))
    (hdisj_stack_storage : ¬ stackRange s0.sp 9472 (sha512HwStorageAddr pl))
    (hdisj_stack_errno : ∀ a, stackRange s0.sp 9472 a → ¬ inRange (s0.tpidrEl0 - 0xa4#64) 4 a)
    (hdisj_storage_errno : ¬ inRange (s0.tpidrEl0 - 0xa4#64) 4 (sha512HwStorageAddr pl))
    (hdisj_w_pk : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a → ¬ inRange pkPtr 32 a)
    (hdisj_w_msg : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a → ¬ inRange msgPtr msgBs.length a)
    (hdisj_w_sig : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a → ¬ inRange sigPtr sigBs.length a)
    (hdisj_w_libc : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a → ¬ inRange (pl.symAddr "__libc" + 8#64) 8 a)
    (hdisj_w_auxv : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a → ¬ inRange auxvPtr ((pairs.length + 1) * 16) a)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hpl : VerifySigPlacement pl)
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s0.mem.cells a) →
      memPool m frozenDom ⊢ |==> VerifySigLoadedCtx pl) :
    StepReaches Program.pureMem (fun sf =>
      Stage1HookPost (verifySigWritableDom pl s0.sp s0.tpidrEl0) s0 sf ∧
      sf.readReg64 Reg.x0 = (if publicKeyVerifySigPure pk msgBs sigBs then 1#64 else 0#64) ∧
      (sf.mem.read8 (sha512HwStorageAddr pl) = 0xff#8 ∨
       sf.mem.read8 (sha512HwStorageAddr pl) = 1#8)) s0 := by
  let stackBase : BitVec 64 := s0.sp - 9472#64
  let storageAddr : BitVec 64 := sha512HwStorageAddr pl
  let errnoAddr : BitVec 64 := s0.tpidrEl0 - 0xa4#64
  let libcAuxvAddr : BitVec 64 := pl.symAddr "__libc" + 8#64
  let stackBs : List (BitVec 8) := s0.mem.readBytes stackBase 9472
  let storageBs : List (BitVec 8) := s0.mem.readBytes storageAddr 1
  let errnoBs : List (BitVec 8) := s0.mem.readBytes errnoAddr 4
  have hStack_len : stackBs.length = 9472 := readBytes_length s0.mem 9472 stackBase
  have hStorage_len : storageBs.length = 1 := readBytes_length s0.mem 1 storageAddr
  have hErrno_len : errnoBs.length = 4 := readBytes_length s0.mem 4 errnoAddr
  have hStorage_eq : storageBs = [s0.mem.read8 storageAddr] := rfl
  have hErrno_eq : errnoBs = Arm64.leBytes32 (s0.mem.read32 errnoAddr) :=
    (leBytes32_read32_eq_readBytes4 s0.mem errnoAddr).symm
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  have hlibc_len : (Arm64.leBytes64 auxvPtr).length = 8 := by simp [Arm64.leBytes64]
  have hauxv_len : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 :=
    encodeAuxvPairs_length pairs
  let hStack : GroundHeap := rwSliceHeap stackBase stackBs
  let hStorage : GroundHeap := rwSliceHeap storageAddr storageBs
  let hErrno : GroundHeap := rwSliceHeap errnoAddr errnoBs
  let hPk : GroundHeap := roSliceHeap pkPtr pk.bytes.toList
  let hMsg : GroundHeap := roSliceHeap msgPtr msgBs
  let hSig : GroundHeap := roSliceHeap sigPtr sigBs
  let hLibc : GroundHeap := roSliceHeap libcAuxvAddr (Arm64.leBytes64 auxvPtr)
  let hAuxv : GroundHeap := roSliceHeap auxvPtr (encodeAuxvPairs pairs)
  have hmStack : hStack.Matches s0.mem := rwSliceHeap_matches hstack_rw
  have hmStorage : hStorage.Matches s0.mem := rwSliceHeap_matches hstorage_rw
  have hmErrno : hErrno.Matches s0.mem := rwSliceHeap_matches herrno_rw
  have hmPk : hPk.Matches s0.mem := roSliceHeap_matches hpk_rd
  have hmMsg : hMsg.Matches s0.mem := roSliceHeap_matches hmsg_rd
  have hmSig : hSig.Matches s0.mem := roSliceHeap_matches hsig_rd
  have hmLibc : hLibc.Matches s0.mem := roSliceHeap_matches hlibc_rd
  have hmAuxv : hAuxv.Matches s0.mem := roSliceHeap_matches hauxv_rd
  -- Writable sub-heap: hStack ∪ hStorage ∪ hErrno
  have hd_st_err : hStorage.Disjoint hErrno :=
    groundHeap_disjoint_of_matches_phys hmStorage hmErrno
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun a _ hc => by
        have ha : a = storageAddr :=
          (inRange_one_iff storageAddr a).mp (rwSliceHeap_readBytes_phys_some_iff hc).1
        subst ha
        exact rwSliceHeap_readBytes_phys_none_of_not_inRange hdisj_storage_errno)
      (fun a _ hc => by
        have he : inRange errnoAddr 4 a := (rwSliceHeap_readBytes_phys_some_iff hc).1
        exact rwSliceHeap_readBytes_phys_none_of_not_inRange fun hst => by
          have ha : a = storageAddr := (inRange_one_iff storageAddr a).mp hst
          subst ha; exact hdisj_storage_errno he)
  let hW2 : GroundHeap := hStorage.union hErrno
  have hmW2 : hW2.Matches s0.mem := GroundHeap.union_matches hd_st_err hmStorage hmErrno
  have hW2_dom : ∀ a c, hW2.phys a = some c →
      (a = storageAddr ∨ inRange errnoAddr 4 a) ∧ ∃ b, c = .rw b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h1
      exact ⟨Or.inl ((inRange_one_iff storageAddr a).mp hr), hb⟩
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h2
      exact ⟨Or.inr hr, hb⟩
  have hd_stack_w2 : hStack.Disjoint hW2 :=
    groundHeap_disjoint_of_matches_phys hmStack hmW2
      (fun _ => rfl) (fun _ _ => rfl)
      (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))
      (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ _ hc => Or.inl (rwSliceHeap_readBytes_phys_some_iff hc).2)
      (fun a c hc => Or.inl (hW2_dom a c hc).2)
      (fun a _ hc => by
        have hst : stackRange s0.sp 9472 a := (rwSliceHeap_readBytes_phys_some_iff hc).1
        cases h2a : hW2.phys a with
        | none => rfl
        | some c =>
          rcases (hW2_dom a c h2a).1 with rfl | herr
          · exact False.elim (hdisj_stack_storage hst)
          · exact False.elim (hdisj_stack_errno a hst herr))
      (fun a _ hc => by
        have hw2 := (hW2_dom a _ hc).1
        exact rwSliceHeap_readBytes_phys_none_of_not_inRange fun hst => by
          rcases hw2 with rfl | herr
          · exact hdisj_stack_storage hst
          · exact hdisj_stack_errno a hst herr)
  let hW : GroundHeap := hStack.union hW2
  have hmW : hW.Matches s0.mem := GroundHeap.union_matches hd_stack_w2 hmStack hmW2
  have hW_dom : ∀ a c, hW.phys a = some c →
      verifySigWritableDom pl s0.sp s0.tpidrEl0 a ∧ ∃ b, c = .rw b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := rwSliceHeap_readBytes_phys_some_iff h1
      exact ⟨Or.inl hr, hb⟩
    · obtain ⟨hr, hb⟩ := hW2_dom a c h2
      exact ⟨Or.inr hr, hb⟩
  -- Readable sub-heap: hPk ∪ (hMsg ∪ (hSig ∪ (hLibc ∪ hAuxv)))
  have hd_r4 : hLibc.Disjoint hAuxv :=
    ro_union_disjoint hmLibc hmAuxv
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
  let hR4 : GroundHeap := hLibc.union hAuxv
  have hmR4 : hR4.Matches s0.mem := GroundHeap.union_matches hd_r4 hmLibc hmAuxv
  have hR4_dom : ∀ a c, hR4.phys a = some c →
      (inRange libcAuxvAddr 8 a ∨ inRange auxvPtr ((pairs.length + 1) * 16) a) ∧ ∃ b, c = .ro b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h1
      exact ⟨Or.inl (hlibc_len ▸ hr), hb⟩
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h2
      exact ⟨Or.inr (hauxv_len ▸ hr), hb⟩
  have hd_r3 : hSig.Disjoint hR4 :=
    ro_union_disjoint hmSig hmR4
      (fun _ => rfl) (fun _ _ => rfl)
      (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))
      (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
      (fun a c hc => (hR4_dom a c hc).2)
  let hR3 : GroundHeap := hSig.union hR4
  have hmR3 : hR3.Matches s0.mem := GroundHeap.union_matches hd_r3 hmSig hmR4
  have hR3_dom : ∀ a c, hR3.phys a = some c →
      (inRange sigPtr sigBs.length a ∨ inRange libcAuxvAddr 8 a ∨
        inRange auxvPtr ((pairs.length + 1) * 16) a) ∧ ∃ b, c = .ro b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h1; exact ⟨Or.inl hr, hb⟩
    · obtain ⟨hr, hb⟩ := hR4_dom a c h2; exact ⟨Or.inr hr, hb⟩
  have hd_r2 : hMsg.Disjoint hR3 :=
    ro_union_disjoint hmMsg hmR3
      (fun _ => rfl) (fun _ _ => rfl)
      (groundHeap_union_auth_none (fun _ => rfl) (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl)))
      (groundHeap_union_frag_none (fun _ _ => rfl) (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl)))
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
      (fun a c hc => (hR3_dom a c hc).2)
  let hR2 : GroundHeap := hMsg.union hR3
  have hmR2 : hR2.Matches s0.mem := GroundHeap.union_matches hd_r2 hmMsg hmR3
  have hR2_dom : ∀ a c, hR2.phys a = some c →
      (inRange msgPtr msgBs.length a ∨ inRange sigPtr sigBs.length a ∨
        inRange libcAuxvAddr 8 a ∨ inRange auxvPtr ((pairs.length + 1) * 16) a) ∧ ∃ b, c = .ro b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h1; exact ⟨Or.inl hr, hb⟩
    · obtain ⟨hr, hb⟩ := hR3_dom a c h2; exact ⟨Or.inr hr, hb⟩
  have hd_r1 : hPk.Disjoint hR2 :=
    ro_union_disjoint hmPk hmR2
      (fun _ => rfl) (fun _ _ => rfl)
      (groundHeap_union_auth_none (fun _ => rfl)
        (groundHeap_union_auth_none (fun _ => rfl) (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl))))
      (groundHeap_union_frag_none (fun _ _ => rfl)
        (groundHeap_union_frag_none (fun _ _ => rfl) (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl))))
      (fun _ _ hc => (roSliceHeap_phys_some_iff hc).2)
      (fun a c hc => (hR2_dom a c hc).2)
  let hR : GroundHeap := hPk.union hR2
  have hmR : hR.Matches s0.mem := GroundHeap.union_matches hd_r1 hmPk hmR2
  have hR_dom : ∀ a c, hR.phys a = some c →
      (inRange pkPtr 32 a ∨ inRange msgPtr msgBs.length a ∨ inRange sigPtr sigBs.length a ∨
        inRange libcAuxvAddr 8 a ∨ inRange auxvPtr ((pairs.length + 1) * 16) a) ∧ ∃ b, c = .ro b := by
    intro a c hc
    rcases groundHeap_union_phys_some hc with h1 | h2
    · obtain ⟨hr, hb⟩ := roSliceHeap_phys_some_iff h1; exact ⟨Or.inl (hpk_len ▸ hr), hb⟩
    · obtain ⟨hr, hb⟩ := hR2_dom a c h2; exact ⟨Or.inr hr, hb⟩
  -- Combine writable + readable
  have hd_wr : hW.Disjoint hR :=
    groundHeap_disjoint_of_matches_phys hmW hmR
      (groundHeap_union_auth_none (fun _ => rfl) (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl)))
      (groundHeap_union_frag_none (fun _ _ => rfl) (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl)))
      (groundHeap_union_auth_none (fun _ => rfl)
        (groundHeap_union_auth_none (fun _ => rfl)
          (groundHeap_union_auth_none (fun _ => rfl) (groundHeap_union_auth_none (fun _ => rfl) (fun _ => rfl)))))
      (groundHeap_union_frag_none (fun _ _ => rfl)
        (groundHeap_union_frag_none (fun _ _ => rfl)
          (groundHeap_union_frag_none (fun _ _ => rfl) (groundHeap_union_frag_none (fun _ _ => rfl) (fun _ _ => rfl)))))
      (fun a c hc => Or.inl (hW_dom a c hc).2)
      (fun a c hc => Or.inr (hR_dom a c hc).2)
      (fun a b hc => by
        have hw := (hW_dom a (.rw b) hc).1
        cases hRa : hR.phys a with
        | none => rfl
        | some c =>
          rcases (hR_dom a c hRa).1 with h1 | h2 | h3 | h4 | h5
          · exact False.elim (hdisj_w_pk a hw h1)
          · exact False.elim (hdisj_w_msg a hw h2)
          · exact False.elim (hdisj_w_sig a hw h3)
          · exact False.elim (hdisj_w_libc a hw h4)
          · exact False.elim (hdisj_w_auxv a hw h5))
      (fun a b hc => by rcases (hR_dom a (.rw b) hc).2 with ⟨_, h⟩; cases h)
  let hPre : GroundHeap := hW.union hR
  have hmPre0 : hPre.Matches s0.mem := GroundHeap.union_matches hd_wr hmW hmR
  let rawPreDom : BitVec 64 → Prop := fun a =>
    verifySigWritableDom pl s0.sp s0.tpidrEl0 a ∨
    inRange pkPtr 32 a ∨ inRange msgPtr msgBs.length a ∨ inRange sigPtr sigBs.length a ∨
    inRange libcAuxvAddr 8 a ∨ inRange auxvPtr ((pairs.length + 1) * 16) a
  let preDom : BitVec 64 → Prop := fun a => rawPreDom a ∧ frozenDom a = false
  have hmPre : hPre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) :=
    matches_maskMem_of_rawPreDom hmPre0 fun a c hc => by
      rcases groundHeap_union_phys_some hc with hw | hr
      · exact Or.inl (hW_dom a c hw).1
      · exact Or.inr (hR_dom a c hr).1
  have hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false := by
    intro a ⟨hraw, hnf⟩
    rcases hraw with (hst | rfl | herr) | hpk | hmsg | hsig' | hlibc | hauxv
    · have hp := (hstack_rw (a - stackBase).toNat hst).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have hp := (hstorage_rw 0 (by decide)).1
      simp only [BitVec.add_zero] at hp; rw [hp]; rfl
    · have hp := (herrno_rw (a - errnoAddr).toNat herr).1
      rw [bv64_add_sub_toNat] at hp; rw [hp]; rfl
    · have hx := (hpk_rd (a - pkPtr).toNat (hpk_len.symm ▸ hpk)).2.1
      rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
    · have hx := (hmsg_rd (a - msgPtr).toNat hmsg).2.1
      rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
    · have hx := (hsig_rd (a - sigPtr).toNat hsig').2.1
      rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
    · have hx := (hlibc_rd (a - libcAuxvAddr).toNat (hlibc_len.symm ▸ hlibc)).2.1
      rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
    · have hx := (hauxv_rd (a - auxvPtr).toNat (hauxv_len.symm ▸ hauxv)).2.1
      rw [bv64_add_sub_toNat] at hx
      exact hx.elim id (fun hf => by rw [hnf] at hf; cases hf)
  let P_exact : SepProp :=
    (ptsTo stackBase .full stackBs ∗
      (ptsTo storageAddr .full storageBs ∗ ptsTo errnoAddr .full errnoBs)) ∗
    (ptsTo pkPtr .discarded pk.bytes.toList ∗
      (ptsTo msgPtr .discarded msgBs ∗
        (ptsTo sigPtr .discarded sigBs ∗
          (ptsTo libcAuxvAddr .discarded (Arm64.leBytes64 auxvPtr) ∗
            ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)))))
  have hpre_exact : GroundHoldsExact hPre P_exact :=
    GroundHoldsExact.sep hd_wr
      (GroundHoldsExact.sep hd_stack_w2
        (rwSliceHeap_holdsExact stackBase stackBs (by omega))
        (GroundHoldsExact.sep hd_st_err
          (rwSliceHeap_holdsExact storageAddr storageBs (by omega))
          (rwSliceHeap_holdsExact errnoAddr errnoBs (by omega))))
      (GroundHoldsExact.sep hd_r1
        (roSliceHeap_holdsExact pkPtr pk.bytes.toList (by omega))
        (GroundHoldsExact.sep hd_r2
          (roSliceHeap_holdsExact msgPtr msgBs (by omega))
          (GroundHoldsExact.sep hd_r3
            (roSliceHeap_holdsExact sigPtr sigBs (by omega))
            (GroundHoldsExact.sep hd_r4
              (roSliceHeap_holdsExact libcAuxvAddr (Arm64.leBytes64 auxvPtr) (by omega))
              (roSliceHeap_holdsExact auxvPtr (encodeAuxvPairs pairs) (by omega))))))
  let hwcapInv : SepProp :=
    ptsToU64 libcAuxvAddr .discarded auxvPtr ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  let heap : Nat → Nat → SepProp := fun _ _ => Sha512HwStorageInv pl ∗ hwcapInv
  let spec : AbiSpec :=
    publicKeyVerifySigSpec publicKeyVerifySigPure heap
      pkPtr msgPtr sigPtr .discarded .discarded .discarded pk msgBs sigBs 0 0 9472
  have hbupd :
      (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp 9472 ∗ spec.pre (MachineRegs.ofState s0)) := by
    have hst_inv : ptsTo storageAddr .full storageBs ⊢ Sha512HwStorageInv pl := by
      rw [hStorage_eq]
      unfold Sha512HwStorageInv
      refine Entails.trans (pure_sepConj_intro_right hstorage_val Entails.rfl) ?_
      exact sepExists_intro
        (fun b => ptsToU8 storageAddr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝)
        (s0.mem.read8 storageAddr)
    have herr_inv :
        (tpidrOwn .discarded s0.tpidrEl0 ∗ ptsTo errnoAddr .full errnoBs) ⊢ ErrnoOwn := by
      rw [hErrno_eq]
      unfold ErrnoOwn
      exact Entails.trans
        (sepExists_intro
          (fun v => tpidrOwn .discarded s0.tpidrEl0 ∗ ptsToU32 errnoAddr .full v)
          (s0.mem.read32 errnoAddr))
        (sepExists_intro
          (fun tp => ∃ₛ v, tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v)
          s0.tpidrEl0)
    have hpk_inv : ptsTo pkPtr .discarded pk.bytes.toList ⊢ PublicKeyAt pkPtr .discarded pk :=
      pure_sepConj_intro_left hpk_bnd Entails.rfl
    have hpure :
        (MachineRegs.ofState s0).x0 = pkPtr ∧
        (MachineRegs.ofState s0).x1 = msgPtr ∧
        (MachineRegs.ofState s0).x2 = BitVec.ofNat 64 msgBs.length ∧
        (MachineRegs.ofState s0).x3 = sigPtr ∧
        (MachineRegs.ofState s0).x4 = BitVec.ofNat 64 sigBs.length ∧
        msgBs.length < 2 ^ 61 ∧ sigBs.length < 2 ^ 61 ∧
        msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧ sigPtr.toNat + sigBs.length ≤ 2 ^ 64 :=
      ⟨hx0, hx1, hx2, hx3, hx4, hmsg_lt, hsig_lt, hmsg_bnd, hsig_bnd⟩
    have hrearr :
        (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) =
          (ptsTo stackBase .full stackBs ∗
            (ptsTo pkPtr .discarded pk.bytes.toList ∗
              ptsTo msgPtr .discarded msgBs ∗
              ptsTo sigPtr .discarded sigBs ∗
              ptsTo storageAddr .full storageBs ∗
              ptsTo libcAuxvAddr .discarded (Arm64.leBytes64 auxvPtr) ∗
              ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
              (tpidrOwn .discarded s0.tpidrEl0 ∗ ptsTo errnoAddr .full errnoBs))) := by
      dsimp only [P_exact]; ac_rfl
    rw [hrearr]
    refine Entails.trans (sepConj_mono_left _ (ptsTo_stack_bupd_stackBelow hsp_ge hStack_len)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine sepConj_mono_right _ ?_
    dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv]
    refine pure_sepConj_intro_left hpure ?_
    refine sepConj_mono hpk_inv ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine sepConj_mono hst_inv ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ herr_inv)
  have hcall := verify_sig_abiCallOk hpl pkPtr msgPtr sigPtr auxvPtr pk msgBs sigBs pairs
    hauxv_nz hauxv_bnd hhw_bit
  have : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb') := fun _ => by
    dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv]
    unfold PublicKeyAt Sha512HwStorageInv ErrnoOwn ptsToU8 ptsToU32 ptsToU64
    infer_instance
  have hreach :=
    abiCallOk_stepReaches_nosvc_exact
      (s0 := s0) (entryPc := pl.symAddr publicKeyVerifySigSym) (cap := 9472)
      (frozenDom := frozenDom) (preDom := preDom) (writableDom := preDom)
      (ctx := VerifySigLoadedCtx pl) (P_exact := P_exact) (spec := spec) (h_pre := hPre)
      hrun hpc hsp16 (Nat.le_refl 9472) hva hsig hfrozen hpre_nx (fun _ hp _ => hp)
      hns_svc (hctx_on_maskMem hctx) hmPre hpre_exact hbupd hcall
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hsf_tp, hcs, hva_sf, hsig_sf, hm_post, hpost_at⟩
  have hpost_spec := hpost_at.entails (sepConj_elim_right _ _)
  dsimp only [spec, publicKeyVerifySigSpec, heap, hwcapInv] at hpost_spec
  obtain ⟨hx0_out, hpost_rest⟩ := GroundHoldsAt.pure_sep_elim hpost_spec
  have hpk_post := hpost_rest.entails (Entails.trans (sepConj_elim_left _ _) (by unfold PublicKeyAt; exact sepConj_elim_right _ _))
  have hmsg_post := hpost_rest.entails (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hsig_post := hpost_rest.entails
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hheap_post := hpost_rest.entails
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  have hstorage_post := hheap_post.entails (sepConj_elim_left _ _)
  have hhwcap_post := hheap_post.entails (sepConj_elim_right _ _)
  have hlibc_post := hhwcap_post.entails (sepConj_elim_left _ _)
  have hauxv_post := hhwcap_post.entails (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  -- Extract updated `STORAGE.0 ∈ {0xff#8, 1#8}` from `Sha512HwStorageInv pl`
  unfold Sha512HwStorageInv at hstorage_post
  obtain ⟨b_st, hst_at⟩ := GroundHoldsAt.exists_elim hstorage_post
  obtain ⟨hb_st, hst_pts⟩ := GroundHoldsAt.pure_sep_elim
    (hst_at.entails (Entails.of_eq (sepConj_comm _ _)))
  have hst_rb : sf.mem.readBytes storageAddr 1 = [b_st] :=
    readBytes_of_ptsTo_full hrel hm_post hst_pts
  have hst_eq : sf.mem.read8 storageAddr = b_st := by
    dsimp only [Mem.readBytes] at hst_rb
    exact List.cons.inj hst_rb |>.1
  have hstorage_out : sf.mem.read8 storageAddr = 0xff#8 ∨ sf.mem.read8 storageAddr = 1#8 := by
    rwa [hst_eq]
  -- Tighten `mem_outside` from `preDom` to `verifySigWritableDom` via `.discarded` read-only inputs
  have hmem_out : ∀ a, ¬ verifySigWritableDom pl s0.sp s0.tpidrEl0 a →
      sf.mem.cells a = s0.mem.cells a := by
    intro a hnw
    by_cases hp : preDom a
    · rcases hp.1 with hw | hpk | hmsg | hsig' | hlibc | hauxv
      · exact False.elim (hnw hw)
      · exact cells_eq_of_ptsTo_discarded hrel hpk_rd hpk_post (hpk_len.symm ▸ hpk)
      · exact cells_eq_of_ptsTo_discarded hrel hmsg_rd hmsg_post hmsg
      · exact cells_eq_of_ptsTo_discarded hrel hsig_rd hsig_post hsig'
      · exact cells_eq_of_ptsTo_discarded hrel hlibc_rd hlibc_post (hlibc_len.symm ▸ hlibc)
      · exact cells_eq_of_ptsTo_discarded hrel hauxv_rd hauxv_post (hauxv_len.symm ▸ hauxv)
    · exact hrel.mem_outside a hp
  have hw_rw : ∀ a, verifySigWritableDom pl s0.sp s0.tpidrEl0 a →
      s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false := fun a hw => by
    rcases hw with hst | rfl | herr
    · have h := hstack_rw (a - stackBase).toNat hst; rwa [bv64_add_sub_toNat] at h
    · have h := hstorage_rw 0 (by decide); simpa only [BitVec.add_zero] using h
    · have h := herrno_rw (a - errnoAddr).toNat herr; rwa [bv64_add_sub_toNat] at h
  exact ⟨mkStage1HookPost hrel hsf_run hsf_pc hsf_tp hcs hva_sf hsig_sf hmem_out hw_rw,
    hx0_out, hstorage_out⟩

end Symbolic.BugInjection.Proofs.CliExec.Stage1HookRules

end
