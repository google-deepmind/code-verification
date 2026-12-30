/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Iris.Algebra.View
public import Iris.Algebra.StepIndexFinite
public import ProofLib.Arm64.Core.MtWorld
public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.SpscRing

import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import ProofLib.Core.Pure.Bytes
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified Lock-Free AArch64 Tagged-Pointer Treiber Stack (`TreiberStack`)

A reusable, zero-TCB (`Role::Proof`), `{Extra}`-polymorphic Iris-ARM64 verification of a
lock-free tagged 64-bit CAS Treiber stack modeled after Go's `lfstack` packed-head layout:

- **Packed 64-bit head word (`lfPack` / `lfUnpackPtr` / `lfUnpackCnt`)**: packs a 48-bit
  8-byte-aligned user-space node pointer `ptr` (`ptr.toNat < 2^48`, `ptr.toNat % 8 = 0`,
  with `0#64` denoting empty) in the upper 45 bits (`ptr <<< 16`) and a 19-bit monotonic
  ABA-prevention counter `cnt < 2^19` in the low 19 bits (`cnt % 2^19`).
- **ABA-free reusable node pool (`TreiberGhostUR`)**: a single discrete `Iris.View` ghost
  camera tracking the monotonic counter `cnt ≤ treiberMaxOps` (`2^19 - 1`), additive
  operation permits `treiberPermit γ k` (preventing 19-bit counter wraparound / ABA), an
  append-only history of `(head, next)` snapshots per counter value, and a dynamically
  extensible pool of registered 8-byte-aligned node link words `[node + 0]` owned inside
  `treiberStackInv` so concurrent `pop`s can always safely `LDR [oldPtr]` even after
  `oldPtr` has been concurrently popped and re-pushed.
- **Arbitrary (possibly non-timeless) payload transfer**: per-node exclusive token
  `treiberNodeTok γ node` accompanies arbitrary `P : BitVec 64 → MtIPropFor Extra` into
  the stack on `push` and back out on `pop` (stripping `▷` automatically via minted `£ 1`
  credits).
- **Verified AArch64 operations**:
  - 64-bit atomic step rules: `wpOneStep_ldar64` (`LDAR Xt, [Xn]`), `wpOneStep_cas64`
    (`CAS* Xs, Xt, [Xn]`).
  - Allocation & dynamic registration: `treiberStack_alloc`, `treiberStack_registerNode`.
  - Machine code specs (preserving `PreservesCalleeRegs`): `treiberStack_isEmpty`
    (mode-polymorphic `m : WpMode`), `treiberStack_push` (`.div`), and `treiberStack_pop`
    (`.div`).
-/

namespace ProofLib.Arm64.Concurrent.Lib

open Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA
open AtomSep AtomSep.MtIris
open _root_.Arm64.Process

-- ============================================================================
-- Section 0: Local BI / AC plumbing
-- ============================================================================

private theorem mtProp_eq_of_bientails {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨fun hp => h.1 n x hp, fun hq => h.2 n x hq⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc P Q R := mtProp_eq_of_bientails (Iris.BI.sep_assoc (P := P) (Q := Q) (R := R))

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm P Q := mtProp_eq_of_bientails (Iris.BI.sep_comm (P := P) (Q := Q))

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := by
  subst h; exact .rfl

private theorem sep_pure_elim {Extra : Nat → Iris.GFunctor}
    {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans
    (Iris.BI.sep_mono_left (Iris.BI.pure_elim' fun hφ =>
      Iris.BI.wand_intro (Entails.trans Iris.BI.sep_elim_right (h hφ))))
    Iris.BI.wand_elim_left

private theorem sep_pure_obs {Extra : Nat → Iris.GFunctor}
    {φ : Prop} {P R Q : MtIPropFor Extra}
    (hobs : P ⊢ iprop(⌜φ⌝)) (hcont : φ → iprop(P ∗ R) ⊢ Q) :
    iprop(P ∗ R) ⊢ Q :=
  Entails.trans (Iris.BI.and_intro (Entails.trans Iris.BI.sep_elim_left hobs) .rfl)
    (Iris.BI.pure_elim_left hcont)

private theorem sep_exists_elim {Extra : Nat → Iris.GFunctor} {α : Sort _}
    {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ a : α, iprop(Φ a ∗ R) ⊢ Q) :
    iprop((∃ a : α, Φ a) ∗ R) ⊢ Q :=
  Entails.trans
    (Iris.BI.sep_mono_left (Iris.BI.exists_elim fun a => Iris.BI.wand_intro (h a)))
    Iris.BI.wand_elim_left

-- ============================================================================
-- Section 1: 64-bit Atomic Step Rules (`wpOneStep_ldar64`, `wpOneStep_cas64`)
-- ============================================================================

private theorem isAligned_w64_of_mod8 {ea : BitVec 64} (h : ea.toNat % 8 = 0) :
    Arm64.MemWidth.isAligned .W64 ea = true := by
  simp only [Arm64.MemWidth.isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  change (ea.toNat &&& 7) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod ea.toNat 3]
  exact h

private theorem leBytes64_len (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl

private theorem read64_of_read8_leBytes64 {m : Arm64.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hw := AtomSep.Pure.word64OfBytesLE_leBytes64 v
  rw [← hw]
  unfold AsmCore.Mem.read64 AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [List.getD, List.getElem?_eq_getElem (show 0 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 1 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 2 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 3 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 4 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 5 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 6 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    List.getElem?_eq_getElem (show 7 < (AsmCore.leBytes64 v).length by rw [leBytes64_len]; omega),
    Option.getD_some]
  generalize (AsmCore.leBytes64 v)[0] = b0
  generalize (AsmCore.leBytes64 v)[1] = b1
  generalize (AsmCore.leBytes64 v)[2] = b2
  generalize (AsmCore.leBytes64 v)[3] = b3
  generalize (AsmCore.leBytes64 v)[4] = b4
  generalize (AsmCore.leBytes64 v)[5] = b5
  generalize (AsmCore.leBytes64 v)[6] = b6
  generalize (AsmCore.leBytes64 v)[7] = b7
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  have hlt64 : i < 64 := hi
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, show i < 32 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, show i < 32 by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega]
      · by_cases h32 : i < 32
        · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega]
        · by_cases h40 : i < 40
          · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega,
              show i - 32 < 8 by omega, show i - 8 - 8 - 8 - 8 = i - 32 by omega]
          · by_cases h48 : i < 48
            · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show ¬(i - 32 < 8) by omega,
                show i - 32 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 = i - 32 - 8 by omega]
            · by_cases h56 : i < 56
              · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 32 < 8) by omega,
                  show ¬(i - 32 - 8 < 8) by omega, show i - 32 - 8 - 8 < 8 by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 = i - 32 - 8 - 8 by omega]
              · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 32 < 8) by omega,
                  show ¬(i - 32 - 8 < 8) by omega, show ¬(i - 32 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 32 - 8 - 8 - 8 by omega]

private theorem ptsTo64_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : Iris.DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (AsmCore.leBytes64 v)))) :
    ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v := by
  have h1 := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hproj : projectTid tid (atTid tid (fragPtsTo addr dq (AsmCore.leBytes64 v))) =
      fragPtsTo addr dq (AsmCore.leBytes64 v) • (Iris.UORA.unit : MachineFrag) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact projectTid_atTid tid _
  have hsingle : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (AsmCore.leBytes64 v) • (Iris.UORA.unit : MachineFrag)) := hproj ▸ h1.2.1
  have hcr := canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hsingle
  refine ⟨by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, leBytes64_len] using hcr.2.1, ?_⟩
  refine read64_of_read8_leBytes64 fun i hi => ?_
  have hi' : i < (AsmCore.leBytes64 v).length := by simpa [leBytes64_len] using hi
  exact hcr.2.2.2 i hi'

private theorem ptsTo64_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) (AsmCore.leBytes64 v)))) :
    ms.shared.mem.canWrite addr 8 = true := by
  have h1 := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hproj : projectTid tid (atTid tid (fragPtsTo addr (.own 1) (AsmCore.leBytes64 v))) =
      fragPtsTo addr (.own 1) (AsmCore.leBytes64 v) • (Iris.UORA.unit : MachineFrag) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact projectTid_atTid tid _
  have hsingle : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) (AsmCore.leBytes64 v) • (Iris.UORA.unit : MachineFrag)) := hproj ▸ h1.2.1
  have huninit := ptsTo_to_uninit_rel (by rw [leBytes64_len]; omega) hsingle
  have hcw := canWrite_of_fragPtsToUninitCore arm64LinuxCpuView huninit
  simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, leBytes64_len] using hcw.2

private theorem ownMtStateAuth_ptsTo64_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : Iris.DFrac} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 8 = true ∧ ms.shared.mem.read64 addr = v⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact Entails.trans (ownMtStateAuth_frag_agree ms _)
    (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ptsTo64_read_of_mtRel hts hrel)

private theorem ownMtStateAuth_ptsTo64_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 64}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 8 = true⌝ := by
  rw [ptsTo64_eq_atTid tid]
  exact Entails.trans (ownMtStateAuth_frag_agree ms _)
    (Iris.BI.pure_mono fun ⟨_, _, hrel⟩ => ptsTo64_canWrite_of_mtRel hts hrel)

private theorem userVaMapped_write64 {m : Arm64.Memory} {addr v : BitVec 64}
    (hva : UserVaMapped m) : UserVaMapped (m.write64 addr v) := by
  intro a ha
  rw [write64_eq_writeBytes_core, perm_writeBytes_core] at ha
  exact hva a ha

private theorem mtStateAuth_update_regs_write64_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {old new : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.write64 ea new)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl)
    (hmon : newMon = none ∨ newMon = ts.exclMon := by exact Or.inl rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsTo64 ea (.own 1) new) := by
  simp only [regsOwnAt_eq, ptsTo64_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (by simp only [GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle, hmem]; exact userVaMapped_write64 hva)
    (mtSigStateInv_applyThreadSingle hts hsig hos)
    (fun f_frame _ _ hrel => ?_)
    (by
      intro _
      rw [mtTpidrDiscardOnly_atTid_iff]
      have h1 : (fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)).tpidr = none := rfl
      rw [h1]; exact trivial)
    (fun ff hdit_f => by
      have hff : MtDitRel ms ff := mtDitRel_mono_right hdit_f
      exact mtDitRel_applyThreadSingle hts hdit hff)
    (by
      intro _
      rw [mtExclMonUnknownOnly_atTid_iff]
      have h1 : (fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)).exclMon =
          some (Iris.Excl.excl ⟨none⟩) := rfl
      rw [h1]; exact trivial)
    (fun hfpcr_inv => mtFpcrInv_applyThreadSingle hts hfpcr_inv hfpcr)
    (fun hmov_inv => mtMovprfxInv_applyThreadSingle hts hmov_inv (hmov (mtMovprfxInv_toThreadSingle hmov_inv hts)))
    (fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap (ms := ms)
        (ms' := ms.applyThreadSingle tid ts s' newMon invOthers)
        (f := atTid tid (fragRegs rb • fragPtsTo ea (.own 1) (AsmCore.leBytes64 old)))
        (f' := atTid tid (fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)))
        (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
        (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
        rfl rfl hzva hcache (exclMonPreservedOrCleared_applyThreadSingle hts hmon) hhw (hcpu := hcpu))
  have h1 := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hsingle_pre : MachineRelProp (ms.toThreadSingle ts)
      ((fragRegs rb • fragPtsTo ea (.own 1) (AsmCore.leBytes64 old)) • projectTid tid f_frame) := by
    simpa [projectTid_op, projectTid_atTid] using h1.2.1
  have hsingle_uninit : MachineRelProp (ms.toThreadSingle ts)
      ((fragRegs rb • fragPtsToUninit ea (AsmCore.leBytes64 new).length) • projectTid tid f_frame) := by
    have hcomm : (fragRegs rb • fragPtsTo ea (.own 1) (AsmCore.leBytes64 old)) • projectTid tid f_frame =
        fragPtsTo ea (.own 1) (AsmCore.leBytes64 old) • (fragRegs rb • projectTid tid f_frame) := by
      rw [Iris.ORA.comm (x := fragRegs rb), Iris.ORA.assoc]
    have hcomm' : (fragRegs rb • fragPtsToUninit ea (AsmCore.leBytes64 new).length) • projectTid tid f_frame =
        fragPtsToUninit ea (AsmCore.leBytes64 new).length • (fragRegs rb • projectTid tid f_frame) := by
      rw [Iris.ORA.comm (x := fragRegs rb), Iris.ORA.assoc]
    rw [hcomm']
    have hlen : (AsmCore.leBytes64 old).length = (AsmCore.leBytes64 new).length := rfl
    rw [← hlen]
    exact ptsTo_to_uninit_rel (by rw [leBytes64_len]; omega) (hcomm ▸ hsingle_pre)
  have hupd_eq_ef : MachineRelProp { s' with exclFails := ts.exclFails }
      ((fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)) • projectTid tid f_frame) := by
    refine machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
      (s := ms.toThreadSingle ts) (s' := { s' with exclFails := ts.exclFails })
      (by simpa [arm64LinuxCpuView, MachineRegs.ofState] using hrb')
      (by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle, write64_eq_writeBytes_core] using hmem)
      (by simpa [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using htpidr)
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle])
      hsingle_uninit
      (by simp [arm64LinuxCpuView, hos])
      (by simp [arm64LinuxCpuView, hos])
      (hicache := fun a => hicache a)
      (hstk := by simp [arm64LinuxCpuView, hos])
  have hsingle_post : MachineRelProp s'
      ((fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)) • projectTid tid f_frame) := by
    have h2 := machineRelProp_exclFails_le (s := { s' with exclFails := ts.exclFails })
      (ef' := s'.exclFails) (by simpa using hexcl) hupd_eq_ef
    simpa using h2
  have hprev_ff : MtMachineRelProp ms f_frame := mtMachineRelProp_mono_right hrel
  have hmon_ff : ✓ ((fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)) •
      projectTid tid f_frame).exclMon := by
    have hpre_mon : ✓ ((atTid tid (fragRegs rb • fragPtsTo ea (.own 1) (AsmCore.leBytes64 old)) • f_frame).threads tid).exclMon :=
      h1.2.2.2.2.1
    simpa [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMon, atTid, toThreadCpu, projectTid,
      fragRegs, fragRegsCore, fragPtsTo, fragPtsToCore] using hpre_mon
  have hhw_ff : ✓ ((fragRegs rb' • fragPtsTo ea (.own 1) (AsmCore.leBytes64 new)) •
      projectTid tid f_frame).hwMon := by
    have hhw_pre := h1.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw_pre
    exact hhw_pre
  exact mtMachineRelProp_applyThreadSingle hts hprev_ff hsingle_post hmon_ff hhw_ff

private theorem wpOneStep_finish_apply {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid os : Tid} {pc' : BitVec 64}
    {ms : GhostMtState} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {tr : List Arm64.Effect} {rem : Nat} {A B C : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (hts_fw : ts.futexWait = none)
    (hrun' : s'.status = .Running) (hpc' : s'.pc = pc')
    (hupd : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms ∗ A) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ B)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms ∗ A ∗
          ownTraceChanAuth tr rem ∗ erasedTrace ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗ C) ⊢
      |==> iprop(∃ ms' : GhostMtState,
                ⌜ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers ∧ GhostMtStepRel ms ms' tid⌝ ∗
                MtStateInterpStop prog stop ms'
                  (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
                (⌜threadNextU ms' tid = .runnable pc'⌝ ∗ B) ∗
                wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                if ms'.nextTid > ms.nextTid
                then threadContU .tot W ms' ms.nextTid ⊤
                else iprop(emp)) := by
  let ms1 := ms.applyThreadSingle tid ts s' newMon invOthers
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hms1_ms : ms1.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms1 tid := ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
  have htn : threadNextU ms1 tid = .runnable pc' := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnext : ¬ ms1.nextTid > ms.nextTid := by simp [ms1, GhostMtState.nextTid, GhostMtState.applyThreadSingle]
  refine bupd_step hupd (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms ∗ A) ∗
            (ownTraceChanAuth tr rem ∗ erasedTrace) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ C) by ac_rfl)) ?_
  refine bupd_step (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            ownMtStateAuth ms1 ∗ ownExclMonAuth ms1 ∗ B ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ C) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem' : Nat, ownTraceChanAuth (Extra := Extra) (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem') ∗
            erasedTrace ∗ ownMtStateAuth ms1 ∗ ownExclMonAuth ms1 ∗ B ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ C) by ac_rfl)) ?_
  refine sep_exists_elim fun rem' => ?_
  refine Entails.trans ?_ Iris.bupd_intro
  refine Entails.trans ?_ (Iris.BI.exists_intro ms1)
  rw [htn, ite_eq_right_iff.mpr (fun h => absurd h hnext)]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms1 ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms1) ∗
            B ∗ (erasedTrace ∗ C)) by ac_rfl)) ?_
  refine Entails.trans (Iris.BI.sep_mono_left
    (mtStateInterpStop_applyThreadSingle_running (prog := prog) (stop := stop) hwf hge hts hrun hts_fw hrun')) ?_
  refine Entails.trans (Iris.BI.sep_mono_right Iris.BI.sep_elim_left) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(emp ∗ MtStateInterpStop prog stop ms1 (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
            B ∗ emp ∗ emp) by
      simp only [mtProp_eq_of_bientails Iris.BI.sep_emp, mtProp_eq_of_bientails Iris.BI.emp_sep]; ac_rfl)) ?_
  refine Iris.BI.sep_mono (Iris.BI.pure_intro ⟨hms1_ms, hrel⟩)
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ (Iris.BI.sep_mono wokenRegsPoolU_applyThreadSingle .rfl)))
  exact Entails.trans Iris.BI.emp_sep.mpr (Iris.BI.sep_mono_left (Iris.BI.pure_intro rfl))

/-- 64-bit load-acquire (`LDAR Xt, [Xn]`). -/
public theorem wpOneStep_ldar64 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Arm64.Reg} {dq : Iris.DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W64 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 8 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            ownMtStateAuth ms ∗ codeWord pc word ∗
            regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_exists_elim fun rem => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hts_pc halign hdec) fun hfetch => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            ownTraceChanAuth tr rem ∗ codeWord pc word ∗ ptsTo64 ea dq v ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea dq v) ∗
            ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗ codeWord pc word ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_ptsTo64_read hts) fun ⟨hcr, hr64⟩ => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownTraceChanAuth tr rem ∗ ptsTo64 ea dq v ∗ regsOwnAt tid rb ∗ codeWord pc word ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_valid ms) fun ⟨hva, hsig⟩ => ?_
  refine sep_pure_obs (ownMtStateAuth_movprfxInv ms) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hdet_exec : (Arm64.execInst (.ldarStlr .W64 true rn rt) (ms.toThreadSingle ts)).Rel
      (Arm64.execInstPure (.ldarStlr .W64 true rn rt) (ms.toThreadSingle ts)) := by
    unfold Arm64.execInst
    rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]; rfl
  have hstep_ex : MtStep prog ms.ms os (execThreadPure ms.ms os ts (.ldarStlr .W64 true rn rt)) :=
    MtStep.exec hge hts_os htrun hts_fw hfetch (by intro h; cases h) hdet_exec
  refine Entails.trans Iris.BI.emp_sep.mpr ?_
  refine Iris.BI.sep_mono (Iris.BI.pure_intro ⟨_, hstep_ex⟩) ?_
  refine Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine Entails.trans Iris.BI.sep_comm.mp ?_
  refine sep_pure_elim fun hmt => ?_
  have hms'_eq : ms'_raw = execThreadPure ms.ms os ts (.ldarStlr .W64 true rn rt) :=
    mtStep_exec_inv hts_os hts_fw hfetch (by intro h; cases h) hmt hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_eq
  have hs_ea : (ms.toThreadSingle ts).readReg64 rn = ea := by
    rw [← hea, ← hrb]; exact (MachineRegs.readReg64_ofState _ _).symm
  let s' := Arm64.execInstPure (.ldarStlr .W64 true rn rt) (ms.toThreadSingle ts)
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hcr
  have hs'_eq : s' = ((ms.toThreadSingle ts).writeReg .W64 rt v).advancePC := by
    dsimp only [s', Arm64.execInstPure]
    rw [checkRegSPAligned_of_ne_sp hrn, hs_ea, huntag, isAligned_w64_of_mod8 hea_align]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.MemWidth.bytes,
      AsmCore.Mem.readSized, GhostMtState.toThreadSingle, MtState.toThreadSingle, hcr, hr64]
  have hrb' : MachineRegs.ofState s' = rb.writeReg64 rt v := by
    rw [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb]; rfl
  have hmem' : s'.mem = ms.shared.mem := by rw [hs'_eq]; rfl
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
      GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]
  have hrun' : s'.status = .Running := by
    rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
      GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun]
  have hmon' : s'.exclMon = ts.exclMon := by
    rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
      GhostMtState.toThreadSingle, MtState.toThreadSingle]
  have hexec : execThreadPure ms.ms os ts (.ldarStlr .W64 true rn rt) =
      ms.ms.applyThreadSingle os ts s' ts.exclMon false := by
    simp [execThreadPure, applyThreadExec, instrMayWriteMem, s', hmon', GhostMtState.toThreadSingle]
  rw [hexec]
  refine Entails.trans (entails_of_ac (show _ =
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms ∗
            (regsOwnAt tid rb ∗ ptsTo64 ea dq v) ∗
            ownTraceChanAuth tr rem ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ codeWord pc word) by ac_rfl)) ?_
  refine wpOneStep_finish_apply hwf hge hl htrun hts_fw hrun' hpc' ?_
  refine bupd_step (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
      (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
        Arm64.CpuState.writeReg64, GhostMtState.toThreadSingle, MtState.toThreadSingle])
      (hicache := fun _ => by rw [hs'_eq]; exact Nat.le_refl _)
      (hfpcr := by rw [hs'_eq]; rfl)
      (hmov := fun h => by rw [hs'_eq]; exact h)
      (hzva := by rw [hs'_eq]; rfl)
      (hcache := by rw [hs'_eq]; rfl)
      (hcpu := by rw [hs'_eq]; rfl))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            ownExclMonAuth ms ∗ ptsTo64 ea dq v) by ac_rfl)) ?_
  refine bupd_step (exclMon_step_ro (ms' := ms.applyThreadSingle tid ts s' ts.exclMon false)
      (by simp [GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle, hmem'])
      (by simp [GhostMtState.nextTid, GhostMtState.applyThreadSingle])
      (exclMonPreserved_applyThreadSingle hts (Or.inr rfl)))
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            ownMtStateAuth (ms.applyThreadSingle tid ts s' ts.exclMon false) ∗
            regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v) by ac_rfl)) ?_
  exact Entails.trans (entails_of_ac (by ac_rfl)) Iris.bupd_intro

/-- 64-bit LSE compare-and-swap (`CAS`/`CASA`/`CASL`/`CASAL Xs, Xt, [Xn]`), requiring `mtCpuLse` (`FEAT_LSE`). -/
public theorem wpOneStep_cas64 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {acq rel : Bool} {rs rn rt : Arm64.Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cas .W64 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 8 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg64 rs old) ∗
          ptsTo64 ea (.own 1) (if old == rb.readReg64 rs then rb.readReg64 rt else old) ∗
          exclMonAt tid none)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ mtCpuLse) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            codeWord pc word ∗
            regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_cpuLse ms) fun hlse => ?_
  refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_elim_left (Q := mtCpuLse (Extra := Extra))) .rfl) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            ownMtStateAuth ms ∗ codeWord pc word ∗
            regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_exists_elim fun rem => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗
            exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hts_pc halign hdec) fun hfetch => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            ownTraceChanAuth tr rem ∗ codeWord pc word ∗ ptsTo64 ea (.own 1) old ∗
            exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_regs_eq hts) fun hrb => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 ea (.own 1) old) ∗
            ownTraceChanAuth tr rem ∗ regsOwnAt tid rb ∗ codeWord pc word ∗
            exclMonAt tid r ∗ erasedTrace ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_ptsTo64_read hts) fun ⟨hcr, hr64⟩ => ?_
  refine sep_pure_obs (ownMtStateAuth_ptsTo64_canWrite hts) fun hcw => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownTraceChanAuth tr rem ∗ ptsTo64 ea (.own 1) old ∗ regsOwnAt tid rb ∗
            codeWord pc word ∗ exclMonAt tid r ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine sep_pure_obs (ownMtStateAuth_valid ms) fun ⟨hva, hsig⟩ => ?_
  refine sep_pure_obs (ownMtStateAuth_movprfxInv ms) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  have hdet_exec : (Arm64.execInst (.cas .W64 acq rel rs rn rt) (ms.toThreadSingle ts)).Rel
      (Arm64.execInstPure (.cas .W64 acq rel rs rn rt) (ms.toThreadSingle ts)) := by
    unfold Arm64.execInst
    rw [show (ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]; rfl
  have hstep_ex : MtStep prog ms.ms os (execThreadPure ms.ms os ts (.cas .W64 acq rel rs rn rt)) :=
    MtStep.exec hge hts_os htrun hts_fw hfetch (by intro h; cases h) hdet_exec
  refine Entails.trans Iris.BI.emp_sep.mpr ?_
  refine Iris.BI.sep_mono (Iris.BI.pure_intro ⟨_, hstep_ex⟩) ?_
  refine Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine Entails.trans Iris.BI.sep_comm.mp ?_
  refine sep_pure_elim fun hmt => ?_
  have hms'_eq : ms'_raw = execThreadPure ms.ms os ts (.cas .W64 acq rel rs rn rt) :=
    mtStep_exec_inv hts_os hts_fw hfetch (by intro h; cases h) hmt hmov
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts)
  subst hms'_eq
  have hs_rn : (ms.toThreadSingle ts).readReg64 rn = ea := by
    rw [← hea, ← hrb]; exact (MachineRegs.readReg64_ofState _ _).symm
  have hs_rs : (ms.toThreadSingle ts).readReg64 rs = rb.readReg64 rs := by
    rw [← hrb]; exact (MachineRegs.readReg64_ofState _ _).symm
  have hs_rt : (ms.toThreadSingle ts).readReg64 rt = rb.readReg64 rt := by
    rw [← hrb]; exact (MachineRegs.readReg64_ofState _ _).symm
  let s' := Arm64.execInstPure (.cas .W64 acq rel rs rn rt) (ms.toThreadSingle ts)
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hcr
  have hs'_raw : s' =
      ((if old == rb.readReg64 rs
        then (ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))
        else (ms.toThreadSingle ts).clearExclMon).writeReg .W64 rs old).advancePC := by
    dsimp only [s', Arm64.execInstPure]
    rw [checkRegSPAligned_of_ne_sp hrn, hs_rn, huntag, isAligned_w64_of_mod8 hea_align, hs_rs, hs_rt]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.MemWidth.bytes,
      AsmCore.Mem.readSized, AsmCore.Mem.writeSized, GhostMtState.toThreadSingle, GhostMtState.shared, MtState.toThreadSingle,
      hcr, hcw, hr64, hlse, Bool.and_self]
  have hmon' : s'.exclMon = none := by
    rw [hs'_raw]
    split <;> simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
      Arm64.CpuState.storeMem, Arm64.CpuState.clearExclMon]
  have hexec : execThreadPure ms.ms os ts (.cas .W64 acq rel rs rn rt) =
      ms.ms.applyThreadSingle os ts s' none true := by
    simp [execThreadPure, applyThreadExec, instrMayWriteMem, s', hmon', GhostMtState.toThreadSingle]
  rw [hexec]
  refine Entails.trans (entails_of_ac (show _ =
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms ∗
            (regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old ∗ exclMonAt tid r) ∗
            ownTraceChanAuth tr rem ∗ erasedTrace ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ codeWord pc word) by ac_rfl)) ?_
  by_cases hcmp : old == rb.readReg64 rs
  · have hs'_eq : s' =
        (((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))).writeReg .W64 rs old).advancePC := by
      simpa [hcmp] using hs'_raw
    have hrb' : MachineRegs.ofState s' = rb.writeReg64 rs old := by
      rw [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      have hset : MachineRegs.ofState ((ms.toThreadSingle ts).storeMem (ms.shared.mem.write64 ea (rb.readReg64 rt))) = rb := by
        simpa [Arm64.CpuState.storeMem, MachineRegs.ofState] using hrb
      rw [hset]; rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd hcmp h)]
    refine wpOneStep_finish_apply hwf hge hl htrun hts_fw
      (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
        Arm64.CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun])
      (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
        Arm64.CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]) ?_
    refine bupd_step (mtStateAuth_update_regs_write64_apply (newMon := none) (invOthers := true)
        hts hva hsig hrb' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
        (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
          Arm64.CpuState.writeReg64, Arm64.CpuState.storeMem, GhostMtState.toThreadSingle, MtState.toThreadSingle])
        (hicache := fun _ => by rw [hs'_eq]; exact Nat.le_refl _)
        (hfpcr := by rw [hs'_eq]; rfl)
        (hmov := fun h => by rw [hs'_eq]; exact h)
        (hzva := by rw [hs'_eq]; rfl)
        (hcache := by rw [hs'_eq]; rfl)
        (hcpu := by rw [hs'_eq]; rfl))
      (entails_of_ac (show _ =
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) old) ∗
              (ownExclMonAuth ms ∗ exclMonAt tid r)) by ac_rfl)) ?_
    refine bupd_step (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := none) (r := r))
      (entails_of_ac (show _ =
        iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
              ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
              regsOwnAt tid (rb.writeReg64 rs old) ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt)) by ac_rfl)) ?_
    exact Entails.trans (entails_of_ac (by ac_rfl)) Iris.bupd_intro
  · have hs'_eq : s' = (((ms.toThreadSingle ts).clearExclMon).writeReg .W64 rs old).advancePC := by
      simpa [hcmp] using hs'_raw
    have hrb' : MachineRegs.ofState s' = rb.writeReg64 rs old := by
      rw [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      have hclr : MachineRegs.ofState (ms.toThreadSingle ts).clearExclMon = rb := by
        simpa [Arm64.CpuState.clearExclMon, MachineRegs.ofState] using hrb
      rw [hclr]; rfl
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcmp)]
    refine wpOneStep_finish_apply hwf hge hl htrun hts_fw
      (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
        Arm64.CpuState.clearExclMon, GhostMtState.toThreadSingle, MtState.toThreadSingle, htrun])
      (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
        Arm64.CpuState.clearExclMon, GhostMtState.toThreadSingle, MtState.toThreadSingle, hts_pc]) ?_
    refine bupd_step (mtStateAuth_update_regs_apply (newMon := none) (invOthers := true)
        hts hva hsig hrb' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
        (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; simp [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
          Arm64.CpuState.writeReg64, Arm64.CpuState.clearExclMon, GhostMtState.toThreadSingle, MtState.toThreadSingle])
        (hicache := fun _ => by rw [hs'_eq]; exact Nat.le_refl _)
        (hfpcr := by rw [hs'_eq]; rfl)
        (hmov := fun h => by rw [hs'_eq]; exact h)
        (hzva := by rw [hs'_eq]; rfl)
        (hcache := by rw [hs'_eq]; rfl)
        (hcpu := by rw [hs'_eq]; rfl))
      (entails_of_ac (show _ =
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
              (ownExclMonAuth ms ∗ exclMonAt tid r) ∗ ptsTo64 ea (.own 1) old) by ac_rfl)) ?_
    refine bupd_step (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := none) (r := r))
      (entails_of_ac (show _ =
        iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
              ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
              regsOwnAt tid (rb.writeReg64 rs old) ∗ ptsTo64 ea (.own 1) old) by ac_rfl)) ?_
    exact Entails.trans (entails_of_ac (by ac_rfl)) Iris.bupd_intro

-- ============================================================================
-- Section 2: Go `lfstack`-style Packed 64-bit Representation
-- ============================================================================

/-- Maximum number of push/pop counter increments supported without 19-bit wraparound (`2^19 - 1`). -/
@[expose] public def treiberMaxOps : Nat := 2 ^ 19 - 1

/-- Valid 8-byte aligned 48-bit user-space pointer (including `0#64` for empty stack). -/
@[expose] public def lfValidPtr (ptr : BitVec 64) : Prop :=
  ptr.toNat < 2 ^ 48 ∧ ptr.toNat % 8 = 0

/-- Valid non-null 8-byte aligned 48-bit user-space stack node address. -/
@[expose] public def lfValidNode (ptr : BitVec 64) : Prop :=
  ptr ≠ 0#64 ∧ lfValidPtr ptr

/-- Pack a 48-bit 8-byte-aligned pointer `ptr` and a 19-bit ABA counter `cnt` into a 64-bit word. -/
@[expose] public def lfPack (ptr : BitVec 64) (cnt : Nat) : BitVec 64 :=
  (ptr <<< 16) ||| BitVec.ofNat 64 (cnt % 2 ^ 19)

/-- Unpack the 48-bit 8-byte-aligned pointer from a packed 64-bit stack head word. -/
@[expose] public def lfUnpackPtr (packed : BitVec 64) : BitVec 64 :=
  (packed >>> 16) &&& 0xFFFFFFFFFFFFFFF8#64

/-- Unpack the 19-bit ABA counter from a packed 64-bit stack head word. -/
@[expose] public def lfUnpackCnt (packed : BitVec 64) : Nat :=
  (packed &&& 0x7FFFF#64).toNat

public theorem lfValidPtr_zero : lfValidPtr 0#64 := by
  simp [lfValidPtr]

public theorem lfPack_zero : lfPack 0#64 0 = 0#64 := by
  rfl

private theorem getLsbD_false_of_lt_two_pow {x : BitVec 64} {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : k ≤ i) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx hpow
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem getLsbD_false_of_mod_eight {x : BitVec 64} {i : Nat}
    (hmod : x.toNat % 8 = 0) (hi : i < 3) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  have h1 : x.toNat = 8 * (x.toNat / 8) := by omega
  rw [h1]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega

private theorem getLsbD_mask_hi {i : Nat} (hi : i < 64) (h3 : 3 ≤ i) :
    (0xFFFFFFFFFFFFFFF8#64).getLsbD i = true := by
  have h : ∀ j : Fin 64, 3 ≤ j.val → (0xFFFFFFFFFFFFFFF8#64).getLsbD j.val = true := by decide
  exact h ⟨i, hi⟩ h3

private theorem getLsbD_mask_cnt {i : Nat} (hi : i < 19) :
    (0x7FFFF#64).getLsbD i = true := by
  have h : ∀ j : Fin 19, (0x7FFFF#64).getLsbD j.val = true := by decide
  exact h ⟨i, hi⟩

public theorem lfUnpackPtr_lfPack {ptr : BitVec 64} {cnt : Nat}
    (hlt : ptr.toNat < 2 ^ 48) (hmod : ptr.toNat % 8 = 0) :
    lfUnpackPtr (lfPack ptr cnt) = ptr := by
  unfold lfUnpackPtr lfPack
  have hc : cnt % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt cnt (by omega)
  generalize cnt % 2 ^ 19 = c at hc
  have hcbv : (BitVec.ofNat 64 c).toNat < 2 ^ 19 := by
    rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h3 : i < 3
  · have hm : (0xFFFFFFFFFFFFFFF8#64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_false, getLsbD_false_of_mod_eight hmod h3]
  · rw [getLsbD_mask_hi hi (by omega), Bool.and_true]
    by_cases h48 : i < 48
    · have hlt64 : 16 + i < 64 := by omega
      have hge19 : 19 ≤ 16 + i := by omega
      have hc0 : (BitVec.ofNat 64 c).getLsbD (16 + i) = false :=
        getLsbD_false_of_lt_two_pow hcbv hge19
      have hge16 : ¬ (16 + i < 16) := by omega
      have hsub : 16 + i - 16 = i := by omega
      have hbt : (BitVec.ofNat 64 c)[16 + i]'hlt64 = false := by
        simpa [BitVec.getLsbD_eq_getElem hlt64] using hc0
      rw [hsub]
      simp [hlt64, hge16, hbt]
    · have hge19 : 19 ≤ 16 + i := by omega
      have hc0 : (BitVec.ofNat 64 c).getLsbD (16 + i) = false :=
        getLsbD_false_of_lt_two_pow hcbv hge19
      have hp0 : ptr.getLsbD i = false := getLsbD_false_of_lt_two_pow hlt (by omega)
      have hge64 : ¬ (16 + i < 64) := by omega
      simp [hge64, hc0, hp0]

public theorem lfUnpackCnt_lfPack {ptr : BitVec 64} {cnt : Nat}
    (hmod : ptr.toNat % 8 = 0) (hcnt : cnt < 2 ^ 19) :
    lfUnpackCnt (lfPack ptr cnt) = cnt := by
  unfold lfUnpackCnt lfPack
  rw [Nat.mod_eq_of_lt hcnt]
  have hcbv_nat : (BitVec.ofNat 64 cnt).toNat = cnt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ((ptr <<< 16) ||| BitVec.ofNat 64 cnt) &&& 0x7FFFF#64 = BitVec.ofNat 64 cnt := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h19 : i < 19
    · rw [getLsbD_mask_cnt h19, Bool.and_true]
      by_cases h16 : i < 16
      · simp [Nat.not_le.mpr h16]
      · have hsub : i - 16 < 3 := by omega
        simp [getLsbD_false_of_mod_eight hmod hsub]
    · have hm : (0x7FFFF#64).getLsbD i = false :=
        getLsbD_false_of_lt_two_pow (k := 19) (by decide) (by omega)
      have hc0 : (BitVec.ofNat 64 cnt).getLsbD i = false :=
        getLsbD_false_of_lt_two_pow (k := 19) (by omega) (by omega)
      rw [hm, Bool.and_false, hc0]
  rw [h1, hcbv_nat]

public theorem lfPack_inj {p1 p2 : BitVec 64} {c1 c2 : Nat}
    (hp1 : lfValidPtr p1) (hp2 : lfValidPtr p2)
    (hc1 : c1 < 2 ^ 19) (hc2 : c2 < 2 ^ 19)
    (heq : lfPack p1 c1 = lfPack p2 c2) :
    p1 = p2 ∧ c1 = c2 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg lfUnpackPtr heq
    rw [lfUnpackPtr_lfPack hp1.1 hp1.2, lfUnpackPtr_lfPack hp2.1 hp2.2] at h
    exact h
  · have h := congrArg lfUnpackCnt heq
    rw [lfUnpackCnt_lfPack hp1.2 hc1, lfUnpackCnt_lfPack hp2.2 hc2] at h
    exact h

public theorem lfUnpackPtr_eq_zero_iff_shr19 (packed : BitVec 64) :
    lfUnpackPtr packed = 0#64 ↔ packed >>> 19 = 0#64 := by
  unfold lfUnpackPtr
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h45 : i < 45
    · have hhi := congrArg (fun bv : BitVec 64 => bv.getLsbD (i + 3)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hhi
      rw [getLsbD_mask_hi (by omega) (by omega), Bool.and_true] at hhi
      have hidx : 16 + (i + 3) = 19 + i := by omega
      simpa [hidx] using hhi
    · exact getLsbD_false_of_lt_two_pow (k := 64) packed.isLt (by omega)
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h3 : i < 3
    · have hm : (0xFFFFFFFFFFFFFFF8#64).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [hm, Bool.and_false]
    · have hhi := congrArg (fun bv : BitVec 64 => bv.getLsbD (i - 3)) h
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hhi
      have hidx : 16 + i = 19 + (i - 3) := by omega
      rw [hidx, hhi, Bool.false_and]

-- ============================================================================
-- Section 3: Machine Code Words & Decode Verification
-- ============================================================================

/-- AArch64 machine code for `treiberIsEmpty(x0 = headAddr) -> x0 ∈ {0, 1}` (6 instructions). -/
@[expose] public def treiberIsEmptyWords : List (BitVec 32) :=
  [ 0xC8DFFC02#32, -- ldar x2, [x0]
    0xD353FC42#32, -- lsr  x2, x2, #19
    0xD2800020#32, -- movz x0, #1
    0xB4000042#32, -- cbz  x2, +8
    0xD2800000#32, -- movz x0, #0
    0xD65F03C0#32  -- ret
  ]

/-- AArch64 machine code for `treiberPush(x0 = headAddr, x1 = nodeAddr)` (12 instructions). -/
@[expose] public def treiberPushWords : List (BitVec 32) :=
  [ 0xC8DFFC02#32, -- ldar  x2, [x0]
    0xD350FC43#32, -- lsr   x3, x2, #16
    0x927DF063#32, -- and   x3, x3, #0xfffffffffffffff8
    0xF9000023#32, -- str   x3, [x1]
    0x92404844#32, -- and   x4, x2, #0x7ffff
    0x91000484#32, -- add   x4, x4, #1
    0xAA014084#32, -- orr   x4, x4, x1, lsl #16
    0xAA0203E5#32, -- mov   x5, x2
    0xC8E2FC04#32, -- casal x2, x4, [x0]
    0xCB050042#32, -- sub   x2, x2, x5
    0xB5FFFEC2#32, -- cbnz  x2, -40
    0xD65F03C0#32  -- ret
  ]

/-- AArch64 machine code for `treiberPop(x0 = headAddr) -> x0` (14 instructions). -/
@[expose] public def treiberPopWords : List (BitVec 32) :=
  [ 0xC8DFFC02#32, -- ldar  x2, [x0]
    0xD350FC43#32, -- lsr   x3, x2, #16
    0x927DF063#32, -- and   x3, x3, #0xfffffffffffffff8
    0xB4000123#32, -- cbz   x3, +36
    0xF9400064#32, -- ldr   x4, [x3]
    0x92404845#32, -- and   x5, x2, #0x7ffff
    0x910004A5#32, -- add   x5, x5, #1
    0xAA0440A4#32, -- orr   x4, x5, x4, lsl #16
    0xAA0203E5#32, -- mov   x5, x2
    0xC8E2FC04#32, -- casal x2, x4, [x0]
    0xCB050042#32, -- sub   x2, x2, x5
    0xB5FFFEA2#32, -- cbnz  x2, -44
    0xAA0303E0#32, -- mov   x0, x3
    0xD65F03C0#32  -- ret
  ]

-- ============================================================================
-- Section 4: Ghost Camera (`TreiberGhostUR`)
-- ============================================================================

/-- Per-node exclusive link-word token value for `TreiberFrag`. -/
public inductive NodeTokVal : Type
  | empty
  | own (link : BitVec 64)
  | invalid
  deriving DecidableEq

@[expose] public def NodeTokVal.op : NodeTokVal → NodeTokVal → NodeTokVal
  | .empty, y => y
  | x, .empty => x
  | _, _ => .invalid

/-- Authoritative state of a lock-free Treiber stack in `TreiberGhostUR`:
    monotonic ABA counter `cnt`, append-only snapshot log `hist : c ↦ (head, headNext)`,
    and registered node pool `pool : nodeAddr ↦ linkWord`. -/
@[ext] public structure TreiberAuthState : Type where
  cnt  : Nat
  hist : Nat → Option (BitVec 64 × BitVec 64)
  pool : BitVec 64 → Option (BitVec 64)

/-- Fragment camera for `TreiberGhostUR`: additive operation permits, persistent counter
    lower bound, persistent history/pool membership observations, and exclusive per-node
    link-word ownership tokens. -/
@[ext] public structure TreiberFrag : Type where
  permits : Nat
  cntLb   : Nat
  histObs : Nat × BitVec 64 × BitVec 64 → Prop
  poolObs : BitVec 64 → Prop
  toks    : BitVec 64 → NodeTokVal

@[expose] public def TreiberFrag.opVal (x y : TreiberFrag) : TreiberFrag where
  permits := x.permits + y.permits
  cntLb   := Nat.max x.cntLb y.cntLb
  histObs := fun p => x.histObs p ∨ y.histObs p
  poolObs := fun a => x.poolObs a ∨ y.poolObs a
  toks    := fun a => NodeTokVal.op (x.toks a) (y.toks a)

@[expose] public def TreiberFrag.unitVal : TreiberFrag where
  permits := 0
  cntLb   := 0
  histObs := fun _ => False
  poolObs := fun _ => False
  toks    := fun _ => .empty

@[expose] public def TreiberFrag.coreVal (x : TreiberFrag) : TreiberFrag where
  permits := 0
  cntLb   := x.cntLb
  histObs := x.histObs
  poolObs := x.poolObs
  toks    := fun _ => .empty

@[expose] public def TreiberFrag.ValidProp (x : TreiberFrag) : Prop :=
  ∀ a : BitVec 64, x.toks a ≠ .invalid

public instance : Iris.COFE (SI := Nat) TreiberFrag := Iris.COFE.ofDiscrete TreiberFrag
public instance : Iris.OFE.Discrete (SI := Nat) TreiberFrag := ⟨fun h => h⟩
public instance (x : TreiberFrag) : Iris.OFE.DiscreteE (SI := Nat) x := ⟨fun h => h⟩

public instance : Iris.CMRA (SI := Nat) TreiberFrag :=
  Iris.CMRA.ofDiscreteTotal TreiberFrag.coreVal TreiberFrag.opVal TreiberFrag.ValidProp
    (fun a b c => by
      ext
      · exact (Nat.add_assoc _ _ _).symm
      · exact (Nat.max_assoc _ _ _).symm
      · exact _root_.or_assoc.symm
      · exact _root_.or_assoc.symm
      · dsimp only [TreiberFrag.opVal]
        cases a.toks _ <;> cases b.toks _ <;> cases c.toks _ <;> rfl)
    (fun a b => by
      ext
      · exact Nat.add_comm _ _
      · exact Nat.max_comm _ _
      · exact _root_.or_comm
      · exact _root_.or_comm
      · dsimp only [TreiberFrag.opVal]
        cases a.toks _ <;> cases b.toks _ <;> rfl)
    (fun x => by
      ext
      · exact Nat.zero_add _
      · exact Nat.max_self _
      · exact Iff.of_eq (_root_.or_self _)
      · exact Iff.of_eq (_root_.or_self _)
      · rfl)
    (fun _ => rfl)
    (fun x y h a hinv => by
      have hy := h a
      simp only [TreiberFrag.opVal, hinv] at hy
      cases hyt : y.toks a <;> simp [hyt, NodeTokVal.op] at hy)
    (fun x y => ⟨TreiberFrag.coreVal y, rfl⟩)

public instance : Iris.ORA.Discrete (SI := Nat) TreiberFrag where
  discrete_valid h := h

public instance : Iris.UCMRA (SI := Nat) TreiberFrag :=
  { toCMRA := inferInstance
    ord_refl := fun x => ⟨TreiberFrag.unitVal, by
      ext
      · exact (Nat.add_zero _).symm
      · exact (Nat.max_zero _).symm
      · exact ⟨fun h => Or.inl h, fun h => h.elim id False.elim⟩
      · exact ⟨fun h => Or.inl h, fun h => h.elim id False.elim⟩
      · change x.toks _ = NodeTokVal.op (x.toks _) .empty
        cases x.toks _ <;> rfl⟩
    unit := TreiberFrag.unitVal
    unit_valid := fun _ h => by cases h
    unit_left_id := fun {x} => by
      ext
      · exact Nat.zero_add _
      · exact Nat.zero_max _
      · exact ⟨fun h => h.elim False.elim id, fun h => Or.inr h⟩
      · exact ⟨fun h => h.elim False.elim id, fun h => Or.inr h⟩
      · rfl
    pcore_unit := rfl }

/-- View relation coupling authoritative `TreiberAuthState` to `TreiberFrag`:
    - `st.cnt + f.permits ≤ treiberMaxOps` (zero 19-bit counter wraparound / ABA),
    - `f.cntLb ≤ st.cnt`,
    - every observed history entry agrees with `st.hist`,
    - every observed pool node is registered in `st.pool`, and
    - every exclusive node link token agrees with `st.pool`. -/
@[expose] public def TreiberViewRel :
    Iris.ViewRel (AtomSep.DiscreteVal TreiberAuthState) TreiberFrag :=
  fun _ st f =>
    st.val.cnt + f.permits ≤ treiberMaxOps ∧
    f.cntLb ≤ st.val.cnt ∧
    (∀ c h nxt, f.histObs (c, h, nxt) → st.val.hist c = some (h, nxt)) ∧
    (∀ a, f.poolObs a → (st.val.pool a).isSome = true) ∧
    (∀ a, match f.toks a with
      | .empty => True
      | .own l => st.val.pool a = some l
      | .invalid => False)

public instance instIsViewRelTreiber : Iris.IsViewRel TreiberViewRel :=
  Iris.IsViewRel.ofMonoInc (R := TreiberViewRel)
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      rcases hrel with ⟨hperm, hlb, hhist, hpool, htok⟩
      refine ⟨by dsimp [TreiberFrag.opVal, Iris.ORA.op] at hperm; omega,
        (Nat.max_le.mp hlb).1,
        fun c h nxt ho => hhist c h nxt (Or.inl ho),
        fun a ho => hpool a (Or.inl ho),
        fun a => ?_⟩
      have hta := htok a
      cases h2 : b2.toks a with
      | empty => trivial
      | own l =>
        cases hbf_a : bf.toks a with
        | empty => simpa [Iris.ORA.op, TreiberFrag.opVal, h2, hbf_a, NodeTokVal.op] using hta
        | own _ => simp [Iris.ORA.op, TreiberFrag.opVal, h2, hbf_a, NodeTokVal.op] at hta
        | invalid => simp [Iris.ORA.op, TreiberFrag.opVal, h2, hbf_a, NodeTokVal.op] at hta
      | invalid =>
        cases hbf_a : bf.toks a <;> simp [Iris.ORA.op, TreiberFrag.opVal, h2, hbf_a, NodeTokVal.op] at hta)
    (rel_validN := fun _ _ f hrel a hinv => by
      have hta := hrel.2.2.2.2 a
      rw [hinv] at hta
      exact hta)
    (rel_unit := fun _ =>
      ⟨⟨{ cnt := 0, hist := fun _ => none, pool := fun _ => none }⟩,
       ⟨by simp [Iris.HasUnit.unit, TreiberFrag.unitVal, treiberMaxOps], Nat.zero_le _,
        fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ => trivial⟩⟩)

public instance instIsViewRelDiscreteTreiber : Iris.IsViewRelDiscrete TreiberViewRel :=
  ⟨fun _ _ _ h => h⟩

/-- Single-camera discrete `Iris.View` ghost RA for the lock-free Treiber stack. -/
public abbrev TreiberGhostUR : Type := Iris.View TreiberViewRel

public instance instOraDiscreteTreiberGhost : Iris.ORA.Discrete (SI := Nat) TreiberGhostUR :=
  Iris.View.instDiscreteNatOfDiscreteOfIsViewRelDiscrete

private def treiberPermitFrag (k : Nat) : TreiberFrag :=
  { TreiberFrag.unitVal with permits := k }

private def treiberCntLbFrag (c : Nat) : TreiberFrag :=
  { TreiberFrag.unitVal with cntLb := c }

private def treiberHistObsFrag (c : Nat) (h nxt : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with histObs := fun p => p = (c, h, nxt) }

private def treiberPoolObsFrag (a : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with poolObs := fun x => x = a }

private def treiberNodeTokFrag (a link : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with toks := fun x => if x = a then .own link else .empty }

private instance (c : Nat) : Iris.ORA.CoreId (treiberCntLbFrag c) := ⟨rfl⟩
private instance (c : Nat) (h nxt : BitVec 64) : Iris.ORA.CoreId (treiberHistObsFrag c h nxt) := ⟨rfl⟩
private instance (a : BitVec 64) : Iris.ORA.CoreId (treiberPoolObsFrag a) := ⟨rfl⟩

private def treiberAuth {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (st : TreiberAuthState) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (●V (DiscreteVal.mk st))

/-- Additive operation permit (`k` push/pop CAS increments remaining before 19-bit counter cap). -/
public def treiberPermit {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (k : Nat) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V (treiberPermitFrag k))

private def treiberCntLb {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V (treiberCntLbFrag c))

private def treiberHistObs {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) (h nxt : BitVec 64) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V (treiberHistObsFrag c h nxt))

private def treiberPoolMem {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a : BitVec 64) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V (treiberPoolObsFrag a))

private def nodeLinkOwn {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a link : BitVec 64) : MtIPropFor Extra :=
  ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V (treiberNodeTokFrag a link))

/-- Per-node exclusive ownership token for a registered stack node `node`: held by the caller
    while `node` is outside the stack, transferred into `treiberStackInv` on push, and returned
    on pop. -/
public def treiberNodeTok {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (node : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ link : BitVec 64, nodeLinkOwn γ node link)

public instance instTimelessTreiberPermit {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (k : Nat) :
    Timeless (treiberPermit (Extra := Extra) γ k) := by
  unfold treiberPermit; infer_instance

public instance instTimelessTreiberNodeTok {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (node : BitVec 64) :
    Timeless (treiberNodeTok (Extra := Extra) γ node) := by
  unfold treiberNodeTok nodeLinkOwn; infer_instance

private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (st : TreiberAuthState) : Timeless (treiberAuth (Extra := Extra) γ st) := by
  unfold treiberAuth; infer_instance

private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a link : BitVec 64) : Timeless (nodeLinkOwn (Extra := Extra) γ a link) := by
  unfold nodeLinkOwn; infer_instance

private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) : Persistent (treiberCntLb (Extra := Extra) γ c) := by
  unfold treiberCntLb; infer_instance

private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) (h nxt : BitVec 64) :
    Persistent (treiberHistObs (Extra := Extra) γ c h nxt) := by
  unfold treiberHistObs; infer_instance

private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a : BitVec 64) : Persistent (treiberPoolMem (Extra := Extra) γ a) := by
  unfold treiberPoolMem; infer_instance

private theorem treiberFrag_op_eq (a b : TreiberFrag) : a • b = TreiberFrag.opVal a b := rfl

private theorem treiberGhost_frag_unit :
    (◯V TreiberFrag.unitVal : TreiberGhostUR) = Iris.HasUnit.unit := rfl

public theorem treiberPermit_zero {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) :
    (iprop(emp) : MtIPropFor Extra) ⊢ treiberPermit γ 0 := by
  unfold treiberPermit
  have h0 : (◯V (treiberPermitFrag 0) : TreiberGhostUR) = Iris.HasUnit.unit := rfl
  rw [h0, ownInG_unit]

public theorem treiberPermit_op {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (a b : Nat) :
    treiberPermit (Extra := Extra) γ (a + b) ⊣⊢
      iprop(treiberPermit γ a ∗ treiberPermit γ b) := by
  unfold treiberPermit
  have hop : (◯V (treiberPermitFrag (a + b)) : TreiberGhostUR) =
      (◯V (treiberPermitFrag a) : TreiberGhostUR) • (◯V (treiberPermitFrag b) : TreiberGhostUR) := by
    change (◯V (treiberPermitFrag (a + b)) : TreiberGhostUR) =
        (◯V (treiberPermitFrag a • treiberPermitFrag b) : TreiberGhostUR)
    congr 1
    rw [treiberFrag_op_eq]
    ext <;> simp [treiberPermitFrag, TreiberFrag.unitVal, TreiberFrag.opVal, NodeTokVal.op]
  rw [hop]
  exact ⟨ownInG_split γ _ _, ownInG_combine γ _ _⟩

public theorem treiberPermit_split {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (a b : Nat) :
    treiberPermit (Extra := Extra) γ (a + b) ⊢
      iprop(treiberPermit γ a ∗ treiberPermit γ b) :=
  (treiberPermit_op γ a b).mp

public theorem treiberPermit_combine {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (a b : Nat) :
    iprop(treiberPermit (Extra := Extra) γ a ∗ treiberPermit γ b) ⊢
      treiberPermit γ (a + b) :=
  (treiberPermit_op γ a b).mpr

private theorem nodeLinkOwn_exclusive {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (a l1 l2 : BitVec 64) :
    iprop(nodeLinkOwn (Extra := Extra) γ a l1 ∗ nodeLinkOwn γ a l2) ⊢ iprop(False) := by
  unfold nodeLinkOwn
  refine Entails.trans (ownInG_valid_2 γ _ _) ?_
  refine Iris.BI.pure_elim' fun hv => ?_
  have hrel := ((Iris.View.frag_valid_iff (R := TreiberViewRel)).mp hv) 0
  rcases hrel with ⟨st, hst⟩
  have hbad := hst.2.2.2.2 a
  change match (treiberNodeTokFrag a l1 • treiberNodeTokFrag a l2).toks a with
    | .empty => True
    | .own l => st.val.pool a = some l
    | .invalid => False at hbad
  rw [treiberFrag_op_eq] at hbad
  simp [TreiberFrag.opVal, treiberNodeTokFrag, NodeTokVal.op] at hbad

public theorem treiberNodeTok_exclusive {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (node : BitVec 64) :
    iprop(treiberNodeTok (Extra := Extra) γ node ∗ treiberNodeTok γ node) ⊢ iprop(False) := by
  unfold treiberNodeTok
  refine sep_exists_elim fun l1 => ?_
  refine Entails.trans Iris.BI.sep_comm.mp ?_
  refine sep_exists_elim fun l2 => ?_
  exact nodeLinkOwn_exclusive γ node l2 l1

private def treiberInitState : TreiberAuthState where
  cnt  := 0
  hist := fun c => if c = 0 then some (0#64, 0#64) else none
  pool := fun _ => none

private theorem treiberAuth_alloc_fupd {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (E : CoPset) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, treiberAuth γ treiberInitState ∗ treiberPermit γ treiberMaxOps) := by
  have hv : ✓ ((●V (DiscreteVal.mk treiberInitState) : TreiberGhostUR) •
      ◯V (treiberPermitFrag treiberMaxOps)) := by
    rw [Iris.View.auth_one_op_frag_valid_iff]
    intro _
    exact ⟨by simp [treiberInitState, treiberPermitFrag], Nat.zero_le _,
      fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ => trivial⟩
  refine Entails.trans (ownInG_alloc_fupd E hv) ?_
  refine Iris.fupd_mono (Iris.BI.exists_elim fun γ => ?_)
  refine Entails.trans (ownInG_split γ _ _) ?_
  exact Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) γ .rfl

private theorem treiberAuth_permit_bound {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (k : Nat) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ treiberPermit γ k) ⊢
      ⌜st.cnt + k ≤ treiberMaxOps⌝ := by
  unfold treiberAuth treiberPermit
  refine Entails.trans (ownInG_valid_2 γ _ _) (Iris.BI.pure_mono fun hv => ?_)
  exact (((Iris.View.auth_one_op_frag_valid_iff (R := TreiberViewRel)).mp hv) 0).1

private theorem treiberAuth_cntLb_le {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (c : Nat) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ treiberCntLb γ c) ⊢ ⌜c ≤ st.cnt⌝ := by
  unfold treiberAuth treiberCntLb
  refine Entails.trans (ownInG_valid_2 γ _ _) (Iris.BI.pure_mono fun hv => ?_)
  exact (((Iris.View.auth_one_op_frag_valid_iff (R := TreiberViewRel)).mp hv) 0).2.1

private theorem treiberAuth_histObs_eq {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (c : Nat) (h nxt : BitVec 64) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ treiberHistObs γ c h nxt) ⊢
      ⌜st.hist c = some (h, nxt)⌝ := by
  unfold treiberAuth treiberHistObs
  refine Entails.trans (ownInG_valid_2 γ _ _) (Iris.BI.pure_mono fun hv => ?_)
  exact (((Iris.View.auth_one_op_frag_valid_iff (R := TreiberViewRel)).mp hv) 0).2.2.1 c h nxt rfl

private theorem treiberAuth_poolMem_some {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (a : BitVec 64) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ treiberPoolMem γ a) ⊢
      ⌜(st.pool a).isSome = true⌝ := by
  unfold treiberAuth treiberPoolMem
  refine Entails.trans (ownInG_valid_2 γ _ _) (Iris.BI.pure_mono fun hv => ?_)
  exact (((Iris.View.auth_one_op_frag_valid_iff (R := TreiberViewRel)).mp hv) 0).2.2.2.1 a rfl

private theorem treiberAuth_nodeLink_eq {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (a link : BitVec 64) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ nodeLinkOwn γ a link) ⊢
      ⌜st.pool a = some link⌝ := by
  unfold treiberAuth nodeLinkOwn
  refine Entails.trans (ownInG_valid_2 γ _ _) (Iris.BI.pure_mono fun hv => ?_)
  have htok := (((Iris.View.auth_one_op_frag_valid_iff (R := TreiberViewRel)).mp hv) 0).2.2.2.2 a
  simpa [treiberNodeTokFrag] using htok

private theorem treiberAuth_obs_update {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) (f : TreiberFrag)
    (hperm : f.permits = 0) (htoks : ∀ a, f.toks a = .empty)
    (hrel : TreiberViewRel 0 ⟨st⟩ f) :
    treiberAuth (Extra := Extra) γ st ⊢
      |==> iprop(treiberAuth γ st ∗ ownInG (Extra := Extra) (A := TreiberGhostUR) γ (◯V f)) := by
  unfold treiberAuth
  refine Entails.trans (ownInG_update γ ?_) (Iris.bupd_mono (ownInG_split γ _ _))
  have hunit : (●V (DiscreteVal.mk st) : TreiberGhostUR) =
      (●V (DiscreteVal.mk st) : TreiberGhostUR) • ◯V TreiberFrag.unitVal := by
    rw [treiberGhost_frag_unit, Iris.ORA.comm, Iris.UORA.unit_left_id]
  conv => lhs; rw [hunit]
  refine Iris.View.auth_one_op_frag_update (R := TreiberViewRel) fun _ bf hbf => ?_
  rw [treiberFrag_op_eq] at hbf ⊢
  rcases hbf with ⟨hp, hlb, hh, hpo, ht⟩
  rcases hrel with ⟨_, hlb2, hh2, hpo2, _⟩
  refine ⟨by dsimp [TreiberFrag.opVal, TreiberFrag.unitVal] at hp ⊢; omega,
    by
      dsimp [TreiberFrag.opVal, TreiberFrag.unitVal] at hlb hlb2 ⊢
      rw [Nat.max_le] at hlb ⊢
      exact ⟨hlb2, hlb.2⟩,
    fun c h nxt ho => ho.elim (hh2 c h nxt) (fun h2 => hh c h nxt (Or.inr h2)),
    fun a ho => ho.elim (hpo2 a) (fun h2 => hpo a (Or.inr h2)),
    fun a => by
      have hta := ht a
      dsimp [TreiberFrag.opVal, TreiberFrag.unitVal, NodeTokVal.op] at hta ⊢
      rw [htoks a]; exact hta⟩

private theorem treiberAuth_obs_cntLb {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) {c : Nat}
    (hc : c ≤ st.cnt) (hcnt : st.cnt ≤ treiberMaxOps) :
    treiberAuth (Extra := Extra) γ st ⊢
      |==> iprop(treiberAuth γ st ∗ treiberCntLb γ c) :=
  treiberAuth_obs_update γ st (treiberCntLbFrag c) rfl (fun _ => rfl)
    ⟨by simpa [treiberCntLbFrag, TreiberFrag.unitVal] using hcnt, hc,
     fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ => trivial⟩

private theorem treiberAuth_obs_hist {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) {c : Nat} {h nxt : BitVec 64}
    (hh : st.hist c = some (h, nxt)) (hcnt : st.cnt ≤ treiberMaxOps) :
    treiberAuth (Extra := Extra) γ st ⊢
      |==> iprop(treiberAuth γ st ∗ treiberHistObs γ c h nxt) :=
  treiberAuth_obs_update γ st (treiberHistObsFrag c h nxt) rfl (fun _ => rfl)
    ⟨by simpa [treiberHistObsFrag, TreiberFrag.unitVal] using hcnt, Nat.zero_le _,
     fun _ _ _ heq => by cases heq; exact hh, fun _ h => False.elim h, fun _ => trivial⟩

private theorem treiberAuth_obs_pool {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState) {a : BitVec 64}
    (hp : (st.pool a).isSome = true) (hcnt : st.cnt ≤ treiberMaxOps) :
    treiberAuth (Extra := Extra) γ st ⊢
      |==> iprop(treiberAuth γ st ∗ treiberPoolMem γ a) :=
  treiberAuth_obs_update γ st (treiberPoolObsFrag a) rfl (fun _ => rfl)
    ⟨by simpa [treiberPoolObsFrag, TreiberFrag.unitVal] using hcnt, Nat.zero_le _,
     fun _ _ _ h => False.elim h, fun _ heq => by subst heq; exact hp, fun _ => trivial⟩

private theorem treiberAuth_register {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState)
    (node initLink : BitVec 64) (hfresh : st.pool node = none) :
    treiberAuth (Extra := Extra) γ st ⊢
      |==> iprop(treiberAuth γ { st with pool := fun a => if a = node then some initLink else st.pool a } ∗
                 nodeLinkOwn γ node initLink) := by
  unfold treiberAuth nodeLinkOwn
  refine Entails.trans (ownInG_update γ ?_) (Iris.bupd_mono (ownInG_split γ _ _))
  have hunit : (●V (DiscreteVal.mk st) : TreiberGhostUR) =
      (●V (DiscreteVal.mk st) : TreiberGhostUR) • ◯V TreiberFrag.unitVal := by
    rw [treiberGhost_frag_unit, Iris.ORA.comm, Iris.UORA.unit_left_id]
  conv => lhs; rw [hunit]
  refine Iris.View.auth_one_op_frag_update (R := TreiberViewRel) fun _ bf hbf => ?_
  rw [treiberFrag_op_eq] at hbf ⊢
  rcases hbf with ⟨hp, hlb, hh, hpo, ht⟩
  refine ⟨by simpa [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal] using hp,
    by simpa [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal] using hlb,
    fun c h nxt ho => hh c h nxt ho,
    fun a ho => by
      have ha := hpo a ho
      by_cases heq : a = node
      · simp [heq]
      · simp [heq, ha],
    fun a => ?_⟩
  have hta := ht a
  dsimp [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal, NodeTokVal.op] at hta ⊢
  by_cases heq : a = node
  · subst heq
    cases hbf_a : bf.toks a with
    | empty => simp
    | own l => rw [hbf_a] at hta; simp [hfresh] at hta
    | invalid => rw [hbf_a] at hta; exact False.elim hta
  · simp only [heq, ↓reduceIte]
    exact hta

private theorem treiberAuth_setLink {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState)
    (node oldLink newLink : BitVec 64) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ nodeLinkOwn γ node oldLink) ⊢
      |==> iprop(treiberAuth γ { st with pool := fun a => if a = node then some newLink else st.pool a } ∗
                 nodeLinkOwn γ node newLink) := by
  unfold treiberAuth nodeLinkOwn
  refine ownInG_update_2_split γ ?_
  refine Iris.View.auth_one_op_frag_update (R := TreiberViewRel) fun _ bf hbf => ?_
  rw [treiberFrag_op_eq] at hbf ⊢
  rcases hbf with ⟨hp, hlb, hh, hpo, ht⟩
  refine ⟨by simpa [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal] using hp,
    by simpa [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal] using hlb,
    fun c h nxt ho => hh c h nxt ho,
    fun a ho => by
      have ha := hpo a ho
      by_cases heq : a = node
      · simp [heq]
      · simp [heq, ha],
    fun a => ?_⟩
  have hta := ht a
  dsimp [TreiberFrag.opVal, treiberNodeTokFrag, TreiberFrag.unitVal] at hta ⊢
  by_cases heq : a = node
  · subst heq
    simp only [↓reduceIte] at hta ⊢
    cases hbf_a : bf.toks a with
    | empty => simp [NodeTokVal.op]
    | own _ => simp [hbf_a, NodeTokVal.op] at hta
    | invalid => simp [hbf_a, NodeTokVal.op] at hta
  · simp only [heq, ↓reduceIte, NodeTokVal.op] at hta ⊢
    exact hta

private theorem treiberAuth_step_cnt {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (st : TreiberAuthState)
    (newHead newNext : BitVec 64) (hfresh : st.hist (st.cnt + 1) = none) :
    iprop(treiberAuth (Extra := Extra) γ st ∗ treiberPermit γ 1) ⊢
      |==> treiberAuth γ {
        st with
          cnt := st.cnt + 1
          hist := fun c => if c = st.cnt + 1 then some (newHead, newNext) else st.hist c
      } := by
  unfold treiberAuth treiberPermit
  refine ownInG_update_2 γ ?_
  let st' : TreiberAuthState := {
    st with
      cnt := st.cnt + 1
      hist := fun c => if c = st.cnt + 1 then some (newHead, newNext) else st.hist c
  }
  have hunit : (●V (DiscreteVal.mk st') : TreiberGhostUR) =
      (●V (DiscreteVal.mk st') : TreiberGhostUR) • ◯V TreiberFrag.unitVal := by
    rw [treiberGhost_frag_unit, Iris.ORA.comm, Iris.UORA.unit_left_id]
  have hupd : ((●V (DiscreteVal.mk st) : TreiberGhostUR) • ◯V (treiberPermitFrag 1)) ~~>
      ((●V (DiscreteVal.mk st') : TreiberGhostUR) • ◯V TreiberFrag.unitVal) := by
    refine Iris.View.auth_one_op_frag_update (R := TreiberViewRel) fun _ bf hbf => ?_
    rw [treiberFrag_op_eq] at hbf ⊢
    rcases hbf with ⟨hp, hlb, hh, hpo, ht⟩
    refine ⟨by
        dsimp [st', TreiberFrag.opVal, treiberPermitFrag, TreiberFrag.unitVal] at hp ⊢
        omega,
      by
        dsimp [st', TreiberFrag.opVal, treiberPermitFrag, TreiberFrag.unitVal] at hlb ⊢
        omega,
      fun c h nxt ho => by
        have hprev := hh c h nxt ho
        have hne : c ≠ st.cnt + 1 := by
          intro heq; subst heq; simp [hfresh] at hprev
        simpa [st', hne] using hprev,
      fun a ho => hpo a ho,
      fun a => by
        have hta := ht a
        simpa [st', TreiberFrag.opVal, treiberPermitFrag, TreiberFrag.unitVal, NodeTokVal.op] using hta⟩
  rw [← hunit] at hupd
  exact hupd

-- ============================================================================
-- Section 5: Stack Invariant, Allocation, and Dynamic Node Registration
-- ============================================================================

private def stackLinksWf (pool : BitVec 64 → Option (BitVec 64)) : List (BitVec 64) → Prop
  | [] => True
  | a :: rest => pool a = some (rest.headD 0#64) ∧ stackLinksWf pool rest

private theorem stackLinksWf_set_not_mem {pool : BitVec 64 → Option (BitVec 64)}
    {stk : List (BitVec 64)} {node v : BitVec 64}
    (hnot : node ∉ stk) (hwf : stackLinksWf pool stk) :
    stackLinksWf (fun a => if a = node then some v else pool a) stk := by
  induction stk with
  | nil => trivial
  | cons a rest ih =>
    have hne : a ≠ node := fun h => hnot (by simp [h])
    have hnot_rest : node ∉ rest := fun h => hnot (by simp [h])
    exact ⟨by simpa [hne] using hwf.1, ih hnot_rest hwf.2⟩

private def sepPoolPts {Extra : Nat → Iris.GFunctor}
    (pool : BitVec 64 → Option (BitVec 64)) : List (BitVec 64) → MtIPropFor Extra
  | [] => iprop(emp)
  | a :: rest => iprop(ptsTo64 a (.own 1) ((pool a).getD 0#64) ∗ sepPoolPts pool rest)

private instance instTimelessSepPoolPts {Extra : Nat → Iris.GFunctor}
    (pool : BitVec 64 → Option (BitVec 64)) (l : List (BitVec 64)) :
    Timeless (sepPoolPts (Extra := Extra) pool l) := by
  induction l with
  | nil => dsimp [sepPoolPts]; infer_instance
  | cons a rest ih => dsimp [sepPoolPts]; infer_instance

private theorem sepPoolPts_congr {Extra : Nat → Iris.GFunctor}
    {p1 p2 : BitVec 64 → Option (BitVec 64)} {l : List (BitVec 64)}
    (h : ∀ a ∈ l, p1 a = p2 a) :
    sepPoolPts (Extra := Extra) p1 l = sepPoolPts p2 l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp [sepPoolPts]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem sepPoolPts_extract {Extra : Nat → Iris.GFunctor}
    {pool : BitVec 64 → Option (BitVec 64)} {l : List (BitVec 64)} {a : BitVec 64}
    (hmem : a ∈ l) (hnd : l.Nodup) :
    sepPoolPts (Extra := Extra) pool l ⊢
      iprop(ptsTo64 a (.own 1) ((pool a).getD 0#64) ∗
        (∀ v' : BitVec 64, ptsTo64 a (.own 1) v' -∗
          sepPoolPts (fun x => if x = a then some v' else pool x) l)) := by
  induction l with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_rest⟩
    dsimp [sepPoolPts]
    by_cases hax : a = x
    · subst hax
      refine Iris.BI.sep_mono .rfl ?_
      refine Iris.BI.forall_intro fun v' => Iris.BI.wand_intro ?_
      have hcongr : sepPoolPts (Extra := Extra)
          (fun y => if y = a then some v' else pool y) rest = sepPoolPts pool rest :=
        sepPoolPts_congr fun y hy => by
          have hne : y ≠ a := fun h => hx_not (h ▸ hy)
          simp [hne]
      simp only [↓reduceIte, Option.getD_some]
      rw [hcongr]
      exact Iris.BI.sep_comm.mp
    · have hmem_rest : a ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hax
        · exact hr
      refine Entails.trans (Iris.BI.sep_mono .rfl (ih hmem_rest hnd_rest)) ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop(ptsTo64 (Extra := Extra) a (.own 1) ((pool a).getD 0#64) ∗
            (ptsTo64 x (.own 1) ((pool x).getD 0#64) ∗
             (∀ v' : BitVec 64, ptsTo64 a (.own 1) v' -∗
               sepPoolPts (fun y => if y = a then some v' else pool y) rest))) by ac_rfl)) ?_
      refine Iris.BI.sep_mono .rfl ?_
      refine Iris.BI.forall_intro fun v' => Iris.BI.wand_intro ?_
      have hxa : x ≠ a := fun h => hax h.symm
      simp only [hxa, ↓reduceIte]
      refine Entails.trans (entails_of_ac (show _ =
          iprop(ptsTo64 (Extra := Extra) x (.own 1) ((pool x).getD 0#64) ∗
            ((∀ v' : BitVec 64, ptsTo64 a (.own 1) v' -∗
              sepPoolPts (fun y => if y = a then some v' else pool y) rest) ∗
             ptsTo64 a (.own 1) v')) by ac_rfl)) ?_
      refine Iris.BI.sep_mono .rfl ?_
      exact Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim v') .rfl) Iris.BI.wand_elim_left

private def sepStackToks {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (pool : BitVec 64 → Option (BitVec 64)) : List (BitVec 64) → MtIPropFor Extra
  | [] => iprop(emp)
  | a :: rest => iprop(nodeLinkOwn γ a ((pool a).getD 0#64) ∗ sepStackToks γ pool rest)

private instance instTimelessSepStackToks {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (pool : BitVec 64 → Option (BitVec 64))
    (l : List (BitVec 64)) : Timeless (sepStackToks (Extra := Extra) γ pool l) := by
  induction l with
  | nil => dsimp [sepStackToks]; infer_instance
  | cons a rest ih => dsimp [sepStackToks]; infer_instance

private theorem sepStackToks_congr {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName)
    {p1 p2 : BitVec 64 → Option (BitVec 64)} {l : List (BitVec 64)}
    (h : ∀ a ∈ l, p1 a = p2 a) :
    sepStackToks (Extra := Extra) γ p1 l = sepStackToks γ p2 l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp [sepStackToks]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem nodeLinkOwn_sepStackToks_not_mem {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) {pool : BitVec 64 → Option (BitVec 64)}
    {stk : List (BitVec 64)} {a link : BitVec 64} :
    iprop(nodeLinkOwn (Extra := Extra) γ a link ∗ sepStackToks γ pool stk) ⊢ iprop(⌜a ∉ stk⌝) := by
  by_cases hmem : a ∈ stk
  · suffices hfalse :
        iprop(nodeLinkOwn (Extra := Extra) γ a link ∗ sepStackToks γ pool stk) ⊢ iprop(⌜False⌝) by
      exact Entails.trans hfalse (Iris.BI.pure_elim' fun hf => False.elim hf)
    induction stk with
    | nil => cases hmem
    | cons x rest ih =>
      dsimp [sepStackToks]
      rcases List.mem_cons.mp hmem with rfl | hr
      · refine Entails.trans (entails_of_ac (show _ =
            iprop((nodeLinkOwn (Extra := Extra) γ a link ∗
                   nodeLinkOwn γ a ((pool a).getD 0#64)) ∗ sepStackToks γ pool rest) by ac_rfl)) ?_
        exact Entails.trans (Iris.BI.sep_mono (nodeLinkOwn_exclusive γ a _ _) .rfl)
          (sep_pure_elim fun hf => False.elim hf)
      · refine Entails.trans (entails_of_ac (show _ =
            iprop((nodeLinkOwn (Extra := Extra) γ a link ∗ sepStackToks γ pool rest) ∗
                  nodeLinkOwn γ x ((pool x).getD 0#64)) by ac_rfl)) ?_
        exact Entails.trans (Iris.BI.sep_mono (ih hr) .rfl)
          (sep_pure_elim fun hf => False.elim hf)
  · exact Iris.BI.pure_intro hmem

private def sepPayload {Extra : Nat → Iris.GFunctor}
    (P : BitVec 64 → MtIPropFor Extra) : List (BitVec 64) → MtIPropFor Extra
  | [] => iprop(emp)
  | a :: rest => iprop(P a ∗ sepPayload P rest)

private structure TreiberInvWitness where
  st : TreiberAuthState
  poolList : List (BitVec 64)
  stk : List (BitVec 64)

private instance : Inhabited TreiberInvWitness :=
  ⟨⟨treiberInitState, [], []⟩⟩

private structure TreiberInvWf (w : TreiberInvWitness) : Prop where
  cnt_le : w.st.cnt ≤ treiberMaxOps
  pool_nodup : w.poolList.Nodup
  pool_iff : ∀ a, a ∈ w.poolList ↔ (w.st.pool a).isSome = true
  pool_valid : ∀ a, a ∈ w.poolList → lfValidNode a
  stk_nodup : w.stk.Nodup
  stk_sub : ∀ a, a ∈ w.stk → a ∈ w.poolList
  stk_links : stackLinksWf w.st.pool w.stk
  hist_curr : w.st.hist w.st.cnt = some (w.stk.headD 0#64, w.stk.tail.headD 0#64)
  hist_none_gt : ∀ c, w.st.cnt < c → w.st.hist c = none

private theorem TreiberInvWf.head_validPtr {w : TreiberInvWitness} (hwf : TreiberInvWf w) :
    lfValidPtr (w.stk.headD 0#64) := by
  cases h : w.stk with
  | nil => exact lfValidPtr_zero
  | cons a rest => exact (hwf.pool_valid a (hwf.stk_sub a (by simp [h]))).2

private theorem TreiberInvWf.tail_head_validPtr {w : TreiberInvWitness} (hwf : TreiberInvWf w) :
    lfValidPtr (w.stk.tail.headD 0#64) := by
  cases h : w.stk with
  | nil => exact lfValidPtr_zero
  | cons a rest =>
    cases hr : rest with
    | nil => exact lfValidPtr_zero
    | cons b rest' => exact (hwf.pool_valid b (hwf.stk_sub b (by simp [h, hr]))).2

private def treiberTimelessInv {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (headAddr : BitVec 64) (w : TreiberInvWitness) : MtIPropFor Extra :=
  iprop(⌜TreiberInvWf w⌝ ∗
        ptsTo64 headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
        treiberAuth γ w.st ∗
        sepPoolPts w.st.pool w.poolList ∗
        sepStackToks γ w.st.pool w.stk)

private instance instTimelessTreiberTimelessInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (γ : GName) (headAddr : BitVec 64)
    (w : TreiberInvWitness) : Timeless (treiberTimelessInv (Extra := Extra) γ headAddr w) := by
  unfold treiberTimelessInv; infer_instance

/-- Stack invariant tying the packed 64-bit head word at `headAddr`, the ghost authority,
    the registered node link-word pool, the pushed node tokens, and arbitrary payloads `P`. -/
public def treiberStackInv {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (γ : GName) (headAddr : BitVec 64) (P : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ w : TreiberInvWitness, treiberTimelessInv γ headAddr w ∗ sepPayload P w.stk)

/-- Persistent handle witnessing a lock-free Treiber stack at 8-byte-aligned `headAddr`
    in namespace `N`, storing arbitrary (possibly non-timeless) per-node payloads `P`. -/
public def isTreiberStack {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (headAddr : BitVec 64)
    (P : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P))

public instance instPersistentIsTreiberStack {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR] (N : AtomSep.MtIris.Namespace) (γ : GName) (headAddr : BitVec 64)
    (P : BitVec 64 → MtIPropFor Extra) :
    Persistent (isTreiberStack (Extra := Extra) N γ headAddr P) := by
  unfold isTreiberStack; infer_instance

private theorem isTreiberStack_mtCpuLse {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    {N : AtomSep.MtIris.Namespace} {γ : GName} {headAddr : BitVec 64} {P : BitVec 64 → MtIPropFor Extra} :
    isTreiberStack (Extra := Extra) N γ headAddr P ⊢ mtCpuLse := by
  unfold isTreiberStack
  exact Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left

/-- Allocate an empty Treiber stack invariant from `mtCpuLse` and exclusive ownership of the
    zero-initialized 64-bit head word at `headAddr`, returning `isTreiberStack` and all
    `treiberMaxOps` permits. Works for arbitrary (possibly non-timeless) payload predicate `P`. -/
public theorem treiberStack_alloc {Extra : Nat → Iris.GFunctor} [InConstG Extra TreiberGhostUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {headAddr : BitVec 64}
    (P : BitVec 64 → MtIPropFor Extra) (halign : headAddr.toNat % 8 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo64 headAddr (.own 1) 0#64) ⊢
      |={E, E}=> iprop(∃ γ : GName, isTreiberStack N γ headAddr P ∗ treiberPermit γ treiberMaxOps) := by
  have hwf0 : TreiberInvWf ⟨treiberInitState, [], []⟩ :=
    ⟨Nat.zero_le _, List.nodup_nil, fun _ => by simp [treiberInitState], fun _ h => (by cases h),
     List.nodup_nil, fun _ h => (by cases h), trivial, by simp [treiberInitState],
     fun c hc => by simp [treiberInitState, show c ≠ 0 by omega]⟩
  refine Entails.trans Iris.BI.emp_sep.mpr ?_
  refine Entails.trans (Iris.BI.sep_mono (treiberAuth_alloc_fupd (Extra := Extra) E) .rfl) ?_
  refine Entails.trans fupd_frame_r ?_
  refine fupd_elim ?_
  refine sep_exists_elim fun γ => ?_
  have hinv_body :
      iprop(treiberAuth (Extra := Extra) γ treiberInitState ∗ ptsTo64 headAddr (.own 1) 0#64) ⊢
        iprop(▷ treiberStackInv γ headAddr P) := by
    refine Entails.trans ?_ Iris.BI.later_intro
    refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) ⟨treiberInitState, [], []⟩ ?_
    dsimp [treiberTimelessInv, sepPoolPts, sepStackToks, sepPayload]
    have hpack0 : lfPack 0#64 treiberInitState.cnt = 0#64 := lfPack_zero
    rw [hpack0]
    refine Entails.trans Iris.BI.sep_emp.mpr ?_
    refine Iris.BI.sep_mono ?_ .rfl
    refine Entails.trans Iris.BI.emp_sep.mpr ?_
    refine Iris.BI.sep_mono (Iris.BI.pure_intro hwf0) ?_
    refine Entails.trans Iris.BI.sep_emp.mpr ?_
    refine Entails.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr) ?_
    exact entails_of_ac (by ac_rfl)
  refine Entails.trans (entails_of_ac (show _ =
      iprop((treiberAuth (Extra := Extra) γ treiberInitState ∗ ptsTo64 headAddr (.own 1) 0#64) ∗
            (mtCpuLse ∗ treiberPermit γ treiberMaxOps)) by ac_rfl)) ?_
  refine Entails.trans (Iris.BI.sep_mono (Entails.trans hinv_body (inv_alloc_ns N E _)) .rfl) ?_
  refine Entails.trans fupd_frame_r ?_
  refine fupd_mono ?_
  refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) γ ?_
  unfold isTreiberStack
  refine Entails.trans Iris.BI.emp_sep.mpr ?_
  refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro halign) .rfl) ?_
  exact entails_of_ac (by ac_rfl)

/-- Dynamically register a fresh 8-byte-aligned user-space node (`lfValidNode nodeAddr`) into
    the stack's link-word pool, returning exclusive ownership of `treiberNodeTok γ nodeAddr`.
    Can be called before or concurrently with pushes/pops, for arbitrary (possibly non-timeless)
    `P` and without requiring any later credits. -/
public theorem treiberStack_registerNode {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {γ : GName} {headAddr nodeAddr initLink : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra}
    (hsub : N.mask ⊆ E) (hvalid : lfValidNode nodeAddr) :
    iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
          ptsTo64 nodeAddr (.own 1) initLink) ⊢
      |={E, E}=> treiberNodeTok γ nodeAddr := by
  unfold isTreiberStack
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗
            (inv N.mask (treiberStackInv (Extra := Extra) γ headAddr P) ∗
             ptsTo64 nodeAddr (.own 1) initLink)) by ac_rfl)) ?_
  refine sep_pure_elim fun _ => ?_
  refine Entails.trans Iris.BI.sep_elim_right ?_
  refine Entails.trans (Iris.BI.sep_mono (inv_acc N.mask E hsub _) .rfl) ?_
  refine Entails.trans fupd_frame_r ?_
  refine fupd_elim ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(▷ treiberStackInv (Extra := Extra) γ headAddr P ∗
            (ptsTo64 nodeAddr (.own 1) initLink ∗
             (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
  refine Entails.trans (Iris.BI.sep_mono Iris.BI.later_exists.mpr .rfl) ?_
  refine sep_exists_elim fun w => ?_
  refine Entails.trans (Iris.BI.sep_mono Iris.BI.later_sep.mp .rfl) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(▷ treiberTimelessInv (Extra := Extra) γ headAddr w ∗
            (ptsTo64 nodeAddr (.own 1) initLink ∗
             ▷ sepPayload P w.stk ∗
             (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
  refine Entails.trans (Iris.BI.sep_mono (fupd_timeless (E := E \ N.mask)) .rfl) ?_
  refine Entails.trans fupd_frame_r ?_
  refine fupd_elim ?_
  unfold treiberTimelessInv
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜TreiberInvWf w⌝ ∗
            (ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
             treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
             sepStackToks γ w.st.pool w.stk ∗ ptsTo64 nodeAddr (.own 1) initLink ∗
             ▷ sepPayload P w.stk ∗
             (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
  refine sep_pure_elim fun hwf => ?_
  by_cases hmem : nodeAddr ∈ w.poolList
  · refine Entails.trans (entails_of_ac (show _ =
        iprop((sepPoolPts (Extra := Extra) w.st.pool w.poolList ∗
               ptsTo64 nodeAddr (.own 1) initLink) ∗
              (ptsTo64 headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
               treiberAuth γ w.st ∗ sepStackToks γ w.st.pool w.stk ∗
               ▷ sepPayload P w.stk ∗
               (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono (sepPoolPts_extract hmem hwf.pool_nodup) .rfl) .rfl) ?_
    refine Entails.trans (entails_of_ac (show _ =
        iprop((ptsTo64 (Extra := Extra) nodeAddr (.own 1) ((w.st.pool nodeAddr).getD 0#64) ∗
               ptsTo64 nodeAddr (.own 1) initLink) ∗
              ((∀ v' : BitVec 64, ptsTo64 nodeAddr (.own 1) v' -∗
                  sepPoolPts (fun x => if x = nodeAddr then some v' else w.st.pool x) w.poolList) ∗
               ptsTo64 headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
               treiberAuth γ w.st ∗ sepStackToks γ w.st.pool w.stk ∗
               ▷ sepPayload P w.stk ∗
               (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
    exact Entails.trans (Iris.BI.sep_mono (ptsTo64_exclusive nodeAddr (.own 1) _ _) .rfl)
      (sep_pure_elim fun hf => False.elim hf)
  · have hfresh : w.st.pool nodeAddr = none := by
      cases hp : w.st.pool nodeAddr with
      | none => rfl
      | some v =>
        exfalso
        exact hmem ((hwf.pool_iff nodeAddr).mpr (by simp [hp]))
    have hnot_stk : nodeAddr ∉ w.stk := fun hs => hmem (hwf.stk_sub nodeAddr hs)
    let st' : TreiberAuthState :=
      { w.st with pool := fun a => if a = nodeAddr then some initLink else w.st.pool a }
    let w' : TreiberInvWitness := ⟨st', nodeAddr :: w.poolList, w.stk⟩
    have hwf' : TreiberInvWf w' :=
      ⟨hwf.cnt_le,
       List.nodup_cons.mpr ⟨hmem, hwf.pool_nodup⟩,
       fun a => by
         by_cases ha : a = nodeAddr
         · subst ha; simp [w', st']
         · simp [w', st', ha, hwf.pool_iff a],
       fun a ha => by
         rcases List.mem_cons.mp ha with rfl | hr
         · exact hvalid
         · exact hwf.pool_valid a hr,
       hwf.stk_nodup,
       fun a ha => List.mem_cons_of_mem _ (hwf.stk_sub a ha),
       stackLinksWf_set_not_mem hnot_stk hwf.stk_links,
       hwf.hist_curr,
       hwf.hist_none_gt⟩
    refine Entails.trans (entails_of_ac (show _ =
        iprop(treiberAuth (Extra := Extra) γ w.st ∗
              (ptsTo64 headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
               sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk ∗
               ptsTo64 nodeAddr (.own 1) initLink ∗ ▷ sepPayload P w.stk ∗
               (▷ treiberStackInv γ headAddr P -∗ |={E \ N.mask, E}=> emp))) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono
      (Entails.trans (treiberAuth_register γ w.st nodeAddr initLink hfresh)
        (bupd_fupd (E := E \ N.mask))) .rfl) ?_
    refine Entails.trans fupd_frame_r ?_
    refine fupd_elim ?_
    have hpool_eq : sepPoolPts (Extra := Extra) st'.pool w.poolList = sepPoolPts w.st.pool w.poolList :=
      sepPoolPts_congr fun a ha => by
        have hne : a ≠ nodeAddr := fun h => hmem (h ▸ ha)
        simp [st', hne]
    have htoks_eq : sepStackToks (Extra := Extra) γ st'.pool w.stk = sepStackToks γ w.st.pool w.stk :=
      sepStackToks_congr γ fun a ha => by
        have hne : a ≠ nodeAddr := fun h => hnot_stk (h ▸ ha)
        simp [st', hne]
    have hpack_inv :
        iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
              treiberAuth γ st' ∗ ptsTo64 nodeAddr (.own 1) initLink ∗
              sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk ∗
              ▷ sepPayload P w.stk) ⊢
          iprop(▷ treiberStackInv γ headAddr P) := by
      have htl :
          iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
                treiberAuth γ st' ∗ ptsTo64 nodeAddr (.own 1) initLink ∗
                sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk) ⊢
            treiberTimelessInv γ headAddr w' := by
        unfold treiberTimelessInv
        dsimp [w', sepPoolPts]
        have hst'_node : (st'.pool nodeAddr).getD 0#64 = initLink := by simp [st']
        have hst'_cnt : st'.cnt = w.st.cnt := rfl
        rw [hst'_node, hst'_cnt, hpool_eq, htoks_eq]
        refine Entails.trans Iris.BI.emp_sep.mpr ?_
        refine Iris.BI.sep_mono (Iris.BI.pure_intro hwf') ?_
        exact entails_of_ac (by ac_rfl)
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
                 treiberAuth γ st' ∗ ptsTo64 nodeAddr (.own 1) initLink ∗
                 sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk) ∗
                ▷ sepPayload P w.stk) by ac_rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono (Entails.trans htl Iris.BI.later_intro) .rfl) ?_
      refine Entails.trans Iris.BI.later_sep.mpr ?_
      exact Iris.BI.later_mono (Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) w' .rfl)
    refine Entails.trans (entails_of_ac (show _ =
        iprop(((▷ treiberStackInv (Extra := Extra) γ headAddr P -∗ |={E \ N.mask, E}=> emp) ∗
               (ptsTo64 headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
                treiberAuth γ st' ∗ ptsTo64 nodeAddr (.own 1) initLink ∗
                sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk ∗
                ▷ sepPayload P w.stk)) ∗
              nodeLinkOwn γ nodeAddr initLink) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Entails.trans (Iris.BI.sep_mono .rfl hpack_inv) Iris.BI.wand_elim_left) .rfl) ?_
    refine Entails.trans fupd_frame_r ?_
    refine fupd_mono ?_
    refine Entails.trans Iris.BI.emp_sep.mp ?_
    exact Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) initLink .rfl

-- ============================================================================
-- Section 6: Machine-Code Stepping Helpers and Verified Stack Operations
-- ============================================================================

private theorem lfPack_and_cnt_mask {ptr : BitVec 64} {cnt : Nat}
    (hptr : lfValidPtr ptr) (hcnt : cnt < 2 ^ 19) :
    (lfPack ptr cnt &&& 0x7FFFF#64) = BitVec.ofNat 64 cnt := by
  apply BitVec.eq_of_toNat_eq
  have h := lfUnpackCnt_lfPack hptr.2 hcnt
  unfold lfUnpackCnt at h
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem lfPack_from_parts (node : BitVec 64) {cnt : Nat} (hcnt : cnt + 1 < 2 ^ 19) :
    (BitVec.ofNat 64 cnt + 1#64) ||| (node <<< 16) = lfPack node (cnt + 1) := by
  unfold lfPack
  rw [Nat.mod_eq_of_lt hcnt, BitVec.or_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem preservesCalleeRegs_writeReg64_caller {rb : MachineRegs} {idx : BitVec 5}
    {v : BitVec 64} (h : idx = 0#5 ∨ idx = 2#5 ∨ idx = 3#5 ∨ idx = 4#5 ∨ idx = 5#5) :
    PreservesCalleeRegs rb (rb.writeReg64 (.gpr idx) v) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [PreservesCalleeRegs, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem pers_dup {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} [Persistent P] :
    P ⊢ iprop(P ∗ P) :=
  Iris.BI.persistent_sep_dup_mp

private theorem evalBitfield_ubfm64_lsr (d v : BitVec 64) (k : Nat) (hk : k < 64) :
    Arm64.evalBitfield .W64 .UBFM d v k 63 = v >>> k := by
  simp [Arm64.evalBitfield, Nat.mod_eq_of_lt hk,
    show (AsmCore.BitfieldOp.UBFM == AsmCore.BitfieldOp.UBFM) = true by rfl]

private theorem eval_lsr_x2_19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD353FC42#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 2#5) (rb.x2 >>> 19)) := by
  have hdec : Arm64.decode 0xD353FC42#32 = some (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 19 63) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalBitfieldPure,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, evalBitfield_ubfm64_lsr]

private theorem eval_movz_x0_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD2800020#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 0#5) 1#64) := by
  have hdec : Arm64.decode 0xD2800020#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_movz_x0_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD2800000#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 0#5) 0#64) := by
  have hdec : Arm64.decode 0xD2800000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_cbz_x2_8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xB4000042#32 rb =
      some (if rb.x2 == 0#64 then pc + 8#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xB4000042#32 = some (.cbz .W64 false (.gpr 2#5) 8#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD65F03C0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xD65F03C0#32 = some (.ret (.gpr 30#5)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?,
    MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_lsr_x3_16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xD350FC43#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 3#5) (rb.x2 >>> 16)) := by
  have hdec : Arm64.decode 0xD350FC43#32 = some (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 2#5) 16 63) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalBitfieldPure,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, evalBitfield_ubfm64_lsr]

private theorem eval_and_x3_align8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x927DF063#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 3#5) (rb.x3 &&& 0xFFFFFFFFFFFFFFF8#64)) := by
  have hdec : Arm64.decode 0x927DF063#32 =
      some (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xFFFFFFFFFFFFFFF8#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalImmPure, evalLogicalPure,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_and_x4_cnt (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x92404844#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 4#5) (rb.x2 &&& 0x7FFFF#64)) := by
  have hdec : Arm64.decode 0x92404844#32 =
      some (.logicalImm .W64 .AND (.gpr 4#5) (.gpr 2#5) 0x7FFFF#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalImmPure, evalLogicalPure,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_add_x4_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000484#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 4#5) (rb.x4 + 1#64)) := by
  have hdec : Arm64.decode 0x91000484#32 =
      some (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 1#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_orr_x4_x1_lsl16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xAA014084#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 4#5) (rb.x4 ||| (rb.x1 <<< 16))) := by
  have hdec : Arm64.decode 0xAA014084#32 =
      some (.logicalShift .W64 .ORR (.gpr 4#5) (.gpr 4#5) (.gpr 1#5) .LSL 16) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure,
    Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_mov_x5_x2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xAA0203E5#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 5#5) rb.x2) := by
  have hdec : Arm64.decode 0xAA0203E5#32 =
      some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 2#5) .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure,
    Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_sub_x2_x5 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xCB050042#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 2#5) (rb.x2 - rb.x5)) := by
  have hdec : Arm64.decode 0xCB050042#32 =
      some (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry,
    Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_cbnz_x2_m40 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xB5FFFEC2#32 rb =
      some (if rb.x2 != 0#64 then pc + (-40#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xB5FFFEC2#32 = some (.cbz .W64 true (.gpr 2#5) (-40#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_cbz_x3_36 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xB4000123#32 rb =
      some (if rb.x3 == 0#64 then pc + 36#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xB4000123#32 = some (.cbz .W64 false (.gpr 3#5) 36#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_and_x5_cnt (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x92404845#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 5#5) (rb.x2 &&& 0x7FFFF#64)) := by
  have hdec : Arm64.decode 0x92404845#32 =
      some (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 2#5) 0x7FFFF#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalImmPure, evalLogicalPure,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_add_x5_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x910004A5#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 5#5) (rb.x5 + 1#64)) := by
  have hdec : Arm64.decode 0x910004A5#32 =
      some (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 5#5) 1#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_orr_x4_x5_x4_lsl16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xAA0440A4#32 rb =
      some (pc + 4#64, rb.writeReg64 (.gpr 4#5) (rb.x5 ||| (rb.x4 <<< 16))) := by
  have hdec : Arm64.decode 0xAA0440A4#32 =
      some (.logicalShift .W64 .ORR (.gpr 4#5) (.gpr 5#5) (.gpr 4#5) .LSL 16) := by
    decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure,
    Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem eval_cbnz_x2_m44 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xB5FFFEA2#32 rb =
      some (if rb.x2 != 0#64 then pc + (-44#64) else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xB5FFFEA2#32 = some (.cbz .W64 true (.gpr 2#5) (-44#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]

private theorem eval_mov_x0_x3 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xAA0303E0#32 rb = some (pc + 4#64, rb.writeReg64 (.gpr 0#5) rb.x3) := by
  have hdec : Arm64.decode 0xAA0303E0#32 =
      some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 3#5) .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure,
    Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64]

private theorem step_pure_mode {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {w : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = basePc + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run (R := iprop(codeWords (Extra := Extra) basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords basePc ws))
      (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono (codeWords_lookup i hget haddr) .rfl) .rfl) ?_
    exact entails_of_ac (by ac_rfl)
  · exact Entails.trans (entails_of_ac (by ac_rfl)) hcont

private theorem treiber_close_inv_timeless {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {γ : GName} {headAddr : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    (w : TreiberInvWitness) (hwf : TreiberInvWf w) :
    iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
          treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
          sepStackToks γ w.st.pool w.stk ∗ ▷ sepPayload P w.stk) ⊢
      iprop(▷ treiberStackInv γ headAddr P) := by
  have htl :
      iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
            treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
            sepStackToks γ w.st.pool w.stk) ⊢
        treiberTimelessInv γ headAddr w := by
    unfold treiberTimelessInv
    refine Entails.trans Iris.BI.emp_sep.mpr ?_
    exact Iris.BI.sep_mono (Iris.BI.pure_intro hwf) .rfl
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
             treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
             sepStackToks γ w.st.pool w.stk) ∗
            ▷ sepPayload P w.stk) by ac_rfl)) ?_
  refine Entails.trans (Iris.BI.sep_mono (Entails.trans htl Iris.BI.later_intro) .rfl) ?_
  refine Entails.trans Iris.BI.later_sep.mpr ?_
  exact Iris.BI.later_mono (Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) w .rfl)

private theorem treiber_close_inv_now {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {γ : GName} {headAddr : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    (w : TreiberInvWitness) (hwf : TreiberInvWf w) :
    iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
          treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
          sepStackToks γ w.st.pool w.stk ∗ sepPayload P w.stk) ⊢
      treiberStackInv γ headAddr P := by
  refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) w ?_
  unfold treiberTimelessInv
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
             treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
             sepStackToks γ w.st.pool w.stk) ∗
            sepPayload P w.stk) by ac_rfl)) ?_
  refine Iris.BI.sep_mono ?_ .rfl
  refine Entails.trans Iris.BI.emp_sep.mpr ?_
  exact Iris.BI.sep_mono (Iris.BI.pure_intro hwf) .rfl

private theorem treiber_step_inv_timeless {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {headAddr pc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} {R : MtIPropFor Extra}
    (hsub : N.mask ⊆ E)
    (hbody : headAddr.toNat % 8 = 0 → ∀ w : TreiberInvWitness, TreiberInvWf w →
      iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
            treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
            sepStackToks γ w.st.pool w.stk ∗ ▷ sepPayload P w.stk ∗
            isTreiberStack N γ headAddr P ∗ R) ⊢
        wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid (E \ N.mask) pc
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            (▷ treiberStackInv γ headAddr P ∗ threadContOf m (wpModeStop m prog stop) tid E tn)))) :
    iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := isTreiberStack N γ headAddr P)) .rfl) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
            (isTreiberStack N γ headAddr P ∗ R)) by ac_rfl)) ?_
  unfold isTreiberStack
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗
            (inv N.mask (treiberStackInv (Extra := Extra) γ headAddr P) ∗
             (iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P)) ∗ R))) by ac_rfl)) ?_
  refine sep_pure_elim fun hhead_align => ?_
  refine Entails.trans Iris.BI.sep_elim_right ?_
  refine wpModeStop_step_inv hsub .rfl ?_
  refine Entails.trans (Iris.BI.sep_mono Iris.BI.later_exists.mpr .rfl) ?_
  refine sep_exists_elim fun w => ?_
  refine Entails.trans (Iris.BI.sep_mono Iris.BI.later_sep.mp .rfl) ?_
  refine wpOneStepModeStop_timeless_step (A := treiberTimelessInv γ headAddr w)
    (entails_of_ac (show _ =
      iprop(▷ treiberTimelessInv (Extra := Extra) γ headAddr w ∗
            (▷ sepPayload P w.stk ∗
             (iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P)) ∗ R))) by ac_rfl)) ?_
  unfold treiberTimelessInv
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜TreiberInvWf w⌝ ∗
            (ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
             treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
             sepStackToks γ w.st.pool w.stk ∗ ▷ sepPayload P w.stk ∗
             iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P)) ∗ R)) by ac_rfl)) ?_
  refine sep_pure_elim fun hwf => ?_
  exact hbody hhead_align w hwf

private theorem treiber_step_inv_lc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {headAddr pc : BitVec 64}
    {P : BitVec 64 → MtIPropFor Extra} {R : MtIPropFor Extra}
    (hsub : N.mask ⊆ E)
    (hbody : headAddr.toNat % 8 = 0 → ∀ w : TreiberInvWitness, TreiberInvWf w →
      iprop(ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
            treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
            sepStackToks γ w.st.pool w.stk ∗ sepPayload P w.stk ∗
            isTreiberStack N γ headAddr P ∗ R) ⊢
        wpOneStepModeStop .div prog stop (wpStop prog stop) tid (E \ N.mask) pc
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            (treiberStackInv γ headAddr P ∗ threadContOf .div (wpStop prog stop) tid E tn)))) :
    iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗ (£ 1 : MtIPropFor Extra) ∗ R) ⊢
      wpStop prog stop tid E pc := by
  refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := isTreiberStack N γ headAddr P)) .rfl) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
            ((£ 1 : MtIPropFor Extra) ∗ isTreiberStack N γ headAddr P ∗ R)) by ac_rfl)) ?_
  unfold isTreiberStack
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗
            (inv N.mask (treiberStackInv (Extra := Extra) γ headAddr P) ∗ (£ 1 : MtIPropFor Extra) ∗
             (iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P)) ∗ R))) by ac_rfl)) ?_
  refine sep_pure_elim fun hhead_align => ?_
  refine Entails.trans Iris.BI.sep_elim_right ?_
  refine wpStop_step_inv_lc hsub .rfl ?_
  change iprop((∃ w : TreiberInvWitness, treiberTimelessInv γ headAddr w ∗ sepPayload P w.stk) ∗ _) ⊢ _
  refine sep_exists_elim fun w => ?_
  change iprop(((⌜TreiberInvWf w⌝ ∗
    ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
    treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
    sepStackToks γ w.st.pool w.stk) ∗ sepPayload P w.stk) ∗ _) ⊢ _
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜TreiberInvWf w⌝ ∗
            (ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w.stk.headD 0#64) w.st.cnt) ∗
             treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
             sepStackToks γ w.st.pool w.stk ∗ sepPayload P w.stk ∗
             iprop(⌜headAddr.toNat % 8 = 0⌝ ∗ mtCpuLse ∗ inv N.mask (treiberStackInv γ headAddr P)) ∗ R)) by ac_rfl)) ?_
  refine sep_pure_elim fun hwf => ?_
  exact hbody hhead_align w hwf

/-- Mode-polymorphic (`m : WpMode`, both `.tot` and `.div`) specification of `treiberIsEmptyWords`:
    reads the packed head word with `LDAR`, tests whether the unpacked pointer is `0#64`,
    returns `1#64` (empty) or `0#64` (non-empty) in `X0`, and preserves `PreservesCalleeRegs`.
    Works for arbitrary (possibly non-timeless) `P` without consuming any `treiberPermit` or `£ 1`. -/
public theorem treiberStack_isEmpty {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {headAddr isEmptyPc : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : isEmptyPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = headAddr) :
    iprop(codeWords (Extra := Extra) isEmptyPc treiberIsEmptyWords ∗
          isTreiberStack N γ headAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64)⌝ -∗
            regsOwnAt tid rb' -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E isEmptyPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb' ∧ (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64)⌝ -∗
      regsOwnAt tid rb' -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) isEmptyPc treiberIsEmptyWords ∗
    isTreiberStack N γ headAddr P ∗ erasedTrace ∗ regsOwnAt tid rb ∗ K) ⊢ _
  refine Entails.trans (entails_of_ac (show _ =
      iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
            (codeWords isEmptyPc treiberIsEmptyWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ K)) by ac_rfl)) ?_
  refine treiber_step_inv_timeless hsub fun hhead_align w hwf => ?_
  let packed := lfPack (w.stk.headD 0#64) w.st.cnt
  let rb1 := rb.writeReg64 (.gpr 2#5) packed
  refine wpOneStepModeStop_mode_run_of_tot
    (R := iprop(codeWords (Extra := Extra) isEmptyPc treiberIsEmptyWords ∗ erasedTrace ∗
                treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
                sepStackToks γ w.st.pool w.stk ∗ ▷ sepPayload P w.stk ∗
                isTreiberStack N γ headAddr P ∗ K))
    (wpOneStep_ldar64 (ea := headAddr) (dq := .own 1) (v := packed) halign
      (by decide : Arm64.decode 0xC8DFFC02#32 = some (.ldarStlr .W64 true .x0 .x2)) (by decide)
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hhead_align) ?_ ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWords (Extra := Extra) isEmptyPc treiberIsEmptyWords ∗ erasedTrace ∗
              (ptsTo64 headAddr (.own 1) packed ∗ treiberAuth γ w.st ∗
               sepPoolPts w.st.pool w.poolList ∗ sepStackToks γ w.st.pool w.stk ∗
               ▷ sepPayload P w.stk ∗ isTreiberStack N γ headAddr P ∗
               regsOwnAt tid rb ∗ K)) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords isEmptyPc treiberIsEmptyWords))
      (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono (codeWords_lookup (addr := isEmptyPc) 0 rfl (by simp)) .rfl) .rfl) ?_
    exact entails_of_ac (by ac_rfl)
  · rw [threadContOf_runnable]
    refine Entails.trans (entails_of_ac (show _ =
        iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) packed ∗
               treiberAuth γ w.st ∗ sepPoolPts w.st.pool w.poolList ∗
               sepStackToks γ w.st.pool w.stk ∗ ▷ sepPayload P w.stk) ∗
              (codeWords isEmptyPc treiberIsEmptyWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
               (K ∗ isTreiberStack N γ headAddr P))) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (treiber_close_inv_timeless w hwf) ?_) fupd_intro
    -- Step 1 (offset 4): lsr x2, x2, #19
    let rb2 := rb1.writeReg64 (.gpr 2#5) (rb1.x2 >>> 19)
    refine step_pure_mode 1 rfl rfl (mod4_add halign (by decide)) (eval_lsr_x2_19 _ rb1) ?_
    -- Step 2 (offset 8): movz x0, #1
    let rb3 := rb2.writeReg64 (.gpr 0#5) 1#64
    refine step_pure_mode 2 rfl (by bv_omega) (mod4_add (mod4_add halign (by decide)) (by decide))
      (eval_movz_x0_1 _ rb2) ?_
    -- Step 3 (offset 12): cbz x2, +8
    refine step_pure_mode 3 rfl (by bv_omega)
      (mod4_add (mod4_add (mod4_add halign (by decide)) (by decide)) (by decide))
      (eval_cbz_x2_8 _ rb3) ?_
    have hcal1 : PreservesCalleeRegs rb rb1 := preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl))
    have hcal2 : PreservesCalleeRegs rb rb2 := hcal1.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))
    have hcal3 : PreservesCalleeRegs rb rb3 := hcal2.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
    by_cases hzero : rb3.x2 == 0#64
    · rw [ite_eq_left_iff.mpr (fun h => absurd hzero h)]
      -- Step 4a (offset 20): ret (returning 1#64)
      refine step_pure_mode 5 rfl (by bv_omega)
        (by
          have h20 : isEmptyPc + 4#64 + 4#64 + 4#64 + 8#64 = isEmptyPc + 20#64 := by bv_omega
          rw [h20]; exact mod4_add halign (by decide))
        (eval_ret _ rb3) ?_
      rw [hcal3.x30_eq]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((K ∗ regsOwnAt (Extra := Extra) tid rb3) ∗
                (codeWords isEmptyPc treiberIsEmptyWords ∗ isTreiberStack N γ headAddr P ∗ erasedTrace)) by ac_rfl)) ?_
      refine Entails.trans Iris.BI.sep_elim_left ?_
      have hx0_3 : rb3.x0 = 1#64 := by simp [rb3, MachineRegs.writeReg64, MachineRegs.writeGpr]
      have hpost3 : PreservesCalleeRegs rb rb3 ∧ (rb3.x0 = 0#64 ∨ rb3.x0 = 1#64) := ⟨hcal3, Or.inr hx0_3⟩
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim rb3) .rfl) ?_
      refine Entails.trans Iris.BI.emp_sep.mpr ?_
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hpost3) .rfl) ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop(((⌜PreservesCalleeRegs rb rb3 ∧ (rb3.x0 = 0#64 ∨ rb3.x0 = 1#64)⌝ -∗
                  regsOwnAt (Extra := Extra) tid rb3 -∗ wpModeStop m prog stop tid E rb.x30) ∗
                 ⌜PreservesCalleeRegs rb rb3 ∧ (rb3.x0 = 0#64 ∨ rb3.x0 = 1#64)⌝) ∗
                regsOwnAt tid rb3) by ac_rfl)) ?_
      exact Entails.trans (Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl) Iris.BI.wand_elim_left
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hzero)]
      -- Step 4b (offset 16): movz x0, #0
      let rb4 := rb3.writeReg64 (.gpr 0#5) 0#64
      have hcal4 : PreservesCalleeRegs rb rb4 := hcal3.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
      refine step_pure_mode 4 rfl (by bv_omega)
        (by
          have h16 : isEmptyPc + 4#64 + 4#64 + 4#64 + 4#64 = isEmptyPc + 16#64 := by bv_omega
          rw [h16]; exact mod4_add halign (by decide))
        (eval_movz_x0_0 _ rb3) ?_
      -- Step 5b (offset 20): ret (returning 0#64)
      refine step_pure_mode 5 rfl (by bv_omega)
        (by
          have h20 : isEmptyPc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = isEmptyPc + 20#64 := by bv_omega
          rw [h20]; exact mod4_add halign (by decide))
        (eval_ret _ rb4) ?_
      rw [hcal4.x30_eq]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((K ∗ regsOwnAt (Extra := Extra) tid rb4) ∗
                (codeWords isEmptyPc treiberIsEmptyWords ∗ isTreiberStack N γ headAddr P ∗ erasedTrace)) by ac_rfl)) ?_
      refine Entails.trans Iris.BI.sep_elim_left ?_
      have hx0_4 : rb4.x0 = 0#64 := by simp [rb4, MachineRegs.writeReg64, MachineRegs.writeGpr]
      have hpost4 : PreservesCalleeRegs rb rb4 ∧ (rb4.x0 = 0#64 ∨ rb4.x0 = 1#64) := ⟨hcal4, Or.inl hx0_4⟩
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim rb4) .rfl) ?_
      refine Entails.trans Iris.BI.emp_sep.mpr ?_
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hpost4) .rfl) ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop(((⌜PreservesCalleeRegs rb rb4 ∧ (rb4.x0 = 0#64 ∨ rb4.x0 = 1#64)⌝ -∗
                  regsOwnAt (Extra := Extra) tid rb4 -∗ wpModeStop m prog stop tid E rb.x30) ∗
                 ⌜PreservesCalleeRegs rb rb4 ∧ (rb4.x0 = 0#64 ∨ rb4.x0 = 1#64)⌝) ∗
                regsOwnAt tid rb4) by ac_rfl)) ?_
      exact Entails.trans (Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl) Iris.BI.wand_elim_left

private theorem wpStop_loeb_at {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : iprop(▷ (P -∗ wpStop prog stop tid E pc) ∗ P) ⊢ wpStop prog stop tid E pc) :
    P ⊢ wpStop prog stop tid E pc := by
  have hloeb : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(P -∗ wpStop prog stop tid E pc) :=
    Entails.trans (Iris.BI.imp_intro (Entails.trans Iris.BI.and_elim_r (Iris.BI.wand_intro h)))
      Iris.BI.loeb
  exact Entails.trans Iris.BI.emp_sep.mpr
    (Entails.trans (Iris.BI.sep_mono hloeb .rfl) Iris.BI.wand_elim_left)

private theorem bne_sub_zero_of_ne {a b : BitVec 64} (hne : a ≠ b) :
    (a - b != 0#64) = true := by
  have hsub : a - b ≠ 0#64 := fun h => hne (by bv_omega)
  simp [bne_iff_ne, hsub]

/-- `.div`-mode specification of `treiberPushWords`: lock-free tagged 64-bit CAS push of a
    registered node (`nodeAddr`) into the stack at `headAddr`. Consumes `treiberPermit γ 1`,
    the caller's exclusive `treiberNodeTok γ nodeAddr`, and arbitrary (possibly non-timeless)
    payload `P nodeAddr`; preserves `PreservesCalleeRegs` as well as `X0` and `X1`. -/
public theorem treiberStack_push {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {headAddr nodeAddr pushPc : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pushPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = headAddr) (hx1 : rb.x1 = nodeAddr) :
    iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗
          isTreiberStack N γ headAddr P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ P nodeAddr ∗
          (∀ rb' : MachineRegs,
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = headAddr ∧ rb'.x1 = nodeAddr⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E pushPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs,
      ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = headAddr ∧ rb'.x1 = nodeAddr⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗
      wpStop prog stop tid E rb.x30)
  let LoopP : MtIPropFor Extra :=
    iprop(∃ (rb0 : MachineRegs) (r0 : ExclRes),
      ⌜PreservesCalleeRegs rb rb0 ∧ rb0.x0 = headAddr ∧ rb0.x1 = nodeAddr⌝ ∗
      codeWords pushPc treiberPushWords ∗ isTreiberStack N γ headAddr P ∗ erasedTrace ∗
      regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗
      treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ P nodeAddr ∗ K)
  have hentry :
      iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗
            isTreiberStack N γ headAddr P ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗
            treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ P nodeAddr ∗ K) ⊢ LoopP := by
    refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rb ?_
    refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) r ?_
    have hinit : PreservesCalleeRegs rb rb ∧ rb.x0 = headAddr ∧ rb.x1 = nodeAddr :=
      ⟨PreservesCalleeRegs.refl rb, hx0, hx1⟩
    refine Entails.trans Iris.BI.emp_sep.mpr ?_
    exact Iris.BI.sep_mono (Iris.BI.pure_intro hinit) .rfl
  change iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗
    isTreiberStack N γ headAddr P ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗
    treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ P nodeAddr ∗ K) ⊢ _
  refine Entails.trans hentry (wpStop_loeb_at ?_)
  let IH : MtIPropFor Extra := iprop(LoopP -∗ wpStop prog stop tid E pushPc)
  change iprop(▷ IH ∗ LoopP) ⊢ wpStop prog stop tid E pushPc
  refine Entails.trans Iris.BI.sep_comm.mp ?_
  refine sep_exists_elim fun rb0 => sep_exists_elim fun r0 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜PreservesCalleeRegs rb rb0 ∧ rb0.x0 = headAddr ∧ rb0.x1 = nodeAddr⌝ ∗
            (treiberNodeTok (Extra := Extra) γ nodeAddr ∗
             (codeWords pushPc treiberPushWords ∗ isTreiberStack N γ headAddr P ∗ erasedTrace ∗
              regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ ▷ IH))) by ac_rfl)) ?_
  refine sep_pure_elim fun ⟨hcal0, hx0_0, hx1_0⟩ => ?_
  change iprop((∃ curLink : BitVec 64, nodeLinkOwn (Extra := Extra) γ nodeAddr curLink) ∗ _) ⊢ _
  refine sep_exists_elim fun curLink => ?_
  -- Step 0 (offset 0): LDAR x2, [x0] (strips ▷ IH via wpOneStepModeStop_div_run_later_of_tot)
  refine Entails.trans (entails_of_ac (show _ =
      iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
            (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb0 ∗
             exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr curLink ∗
             P nodeAddr ∗ K ∗ ▷ IH)) by ac_rfl)) ?_
  rw [← wpModeStop_div]
  refine treiber_step_inv_timeless (Extra := Extra) (m := .div) hsub fun hhead_align w0 hwf0 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((treiberAuth (Extra := Extra) γ w0.st ∗ treiberPermit γ 1) ∗
            (ptsTo64 headAddr (.own 1) (lfPack (w0.stk.headD 0#64) w0.st.cnt) ∗
             sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
             ▷ sepPayload P w0.stk ∗ isTreiberStack N γ headAddr P ∗
             codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb0 ∗
             exclMonAt tid r0 ∗ nodeLinkOwn γ nodeAddr curLink ∗ P nodeAddr ∗ K ∗ ▷ IH)) by ac_rfl)) ?_
  refine sep_pure_obs (treiberAuth_permit_bound γ w0.st 1) fun hcnt0_perm => ?_
  let oldPtr := w0.stk.headD 0#64
  let oldCnt := w0.st.cnt
  let oldPacked := lfPack oldPtr oldCnt
  have holdPtr : lfValidPtr oldPtr := hwf0.head_validPtr
  have holdCnt_lt : oldCnt + 1 < 2 ^ 19 := by
    have : treiberMaxOps = 2 ^ 19 - 1 := rfl; omega
  let rb1 := rb0.writeReg64 (.gpr 2#5) oldPacked
  refine wpOneStepModeStop_div_run_later_of_tot (L := IH)
    (R := iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                treiberAuth γ w0.st ∗ sepPoolPts w0.st.pool w0.poolList ∗
                sepStackToks γ w0.st.pool w0.stk ∗ ▷ sepPayload P w0.stk ∗
                isTreiberStack N γ headAddr P ∗ exclMonAt tid r0 ∗
                treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr curLink ∗ P nodeAddr ∗ K))
    (wpOneStep_ldar64 (ea := headAddr) (dq := .own 1) (v := oldPacked) halign
      (by decide : Arm64.decode 0xC8DFFC02#32 = some (.ldarStlr .W64 true .x0 .x2))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0_0) hhead_align) ?_ ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
              (ptsTo64 headAddr (.own 1) oldPacked ∗ treiberAuth γ w0.st ∗
               sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
               ▷ sepPayload P w0.stk ∗ isTreiberStack N γ headAddr P ∗
               regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
               nodeLinkOwn γ nodeAddr curLink ∗ P nodeAddr ∗ K ∗ ▷ IH)) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords pushPc treiberPushWords))
      (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono (codeWords_lookup (addr := pushPc) 0 rfl (by simp)) .rfl) .rfl) ?_
    exact entails_of_ac (by ac_rfl)
  · rw [threadContOf_runnable]
    refine Entails.trans (entails_of_ac (show _ =
        iprop((£ 1 : MtIPropFor Extra) ∗
              ((ptsTo64 headAddr (.own 1) oldPacked ∗ treiberAuth γ w0.st ∗
                sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
                ▷ sepPayload P w0.stk) ∗
               (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                (isTreiberStack N γ headAddr P ∗ exclMonAt tid r0 ∗
                 treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr curLink ∗ P nodeAddr ∗ K ∗ IH)))) by ac_rfl)) ?_
    refine Entails.trans Iris.BI.sep_elim_right ?_
    refine Entails.trans (Iris.BI.sep_mono (treiber_close_inv_timeless w0 hwf0) ?_) fupd_intro
    -- Step 1 (offset 4): lsr x3, x2, #16
    let rb2 := rb1.writeReg64 (.gpr 3#5) (rb1.x2 >>> 16)
    refine step_pure_mode (m := .div) 1 rfl rfl (mod4_add halign (by decide)) (eval_lsr_x3_16 _ rb1) ?_
    -- Step 2 (offset 8): and x3, x3, #0xfffffffffffffff8
    let rb3 := rb2.writeReg64 (.gpr 3#5) (rb2.x3 &&& 0xFFFFFFFFFFFFFFF8#64)
    refine step_pure_mode (m := .div) 2 rfl (by bv_omega)
      (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_and_x3_align8 _ rb2) ?_
    have hrb3_x0 : rb3.x0 = headAddr := by simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hx0_0]
    have hrb3_x1 : rb3.x1 = nodeAddr := by simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hx1_0]
    have hrb3_x2 : rb3.x2 = oldPacked := by simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3 = oldPtr := by
      have h : rb3.x3 = lfUnpackPtr oldPacked := by
        simp [rb3, rb2, rb1, lfUnpackPtr, MachineRegs.writeReg64, MachineRegs.writeGpr]
      rw [h]; exact lfUnpackPtr_lfPack holdPtr.1 holdPtr.2
    -- Step 3 (offset 12): STR x3, [x1]
    have hpc12 : pushPc + 4#64 + 4#64 + 4#64 = pushPc + 12#64 := by bv_omega
    rw [hpc12]
    refine Entails.trans (entails_of_ac (show _ =
        iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
              (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr curLink ∗
               P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
    refine treiber_step_inv_timeless (m := .div) hsub fun _ w1 hwf1 => ?_
    refine Entails.trans (entails_of_ac (show _ =
        iprop((treiberAuth (Extra := Extra) γ w1.st ∗ nodeLinkOwn γ nodeAddr curLink) ∗
              (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
               sepPoolPts w1.st.pool w1.poolList ∗ sepStackToks γ w1.st.pool w1.stk ∗
               ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
               codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
    refine sep_pure_obs (treiberAuth_nodeLink_eq γ w1.st nodeAddr curLink) fun hpool1 => ?_
    refine Entails.trans (entails_of_ac (show _ =
        iprop((nodeLinkOwn (Extra := Extra) γ nodeAddr curLink ∗ sepStackToks γ w1.st.pool w1.stk) ∗
              (treiberAuth γ w1.st ∗ ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
               sepPoolPts w1.st.pool w1.poolList ∗ ▷ sepPayload P w1.stk ∗
               isTreiberStack N γ headAddr P ∗ codeWords pushPc treiberPushWords ∗ erasedTrace ∗
               regsOwnAt tid rb3 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
    refine sep_pure_obs (nodeLinkOwn_sepStackToks_not_mem γ) fun hnot_stk1 => ?_
    have hmem1 : nodeAddr ∈ w1.poolList := (hwf1.pool_iff nodeAddr).mpr (by simp [hpool1])
    let st1' : TreiberAuthState :=
      { w1.st with pool := fun a => if a = nodeAddr then some oldPtr else w1.st.pool a }
    let w1' : TreiberInvWitness := ⟨st1', w1.poolList, w1.stk⟩
    have hwf1' : TreiberInvWf w1' :=
      ⟨hwf1.cnt_le, hwf1.pool_nodup,
       fun a => by
         by_cases ha : a = nodeAddr
         · subst ha; simp [w1', st1', hmem1]
         · simp [w1', st1', ha, hwf1.pool_iff a],
       hwf1.pool_valid, hwf1.stk_nodup, hwf1.stk_sub,
       stackLinksWf_set_not_mem hnot_stk1 hwf1.stk_links, hwf1.hist_curr, hwf1.hist_none_gt⟩
    let Wpool1 : MtIPropFor Extra :=
      iprop(∀ v' : BitVec 64, ptsTo64 nodeAddr (.own 1) v' -∗
        sepPoolPts (fun x => if x = nodeAddr then some v' else w1.st.pool x) w1.poolList)
    refine Entails.trans (entails_of_ac (show _ =
        iprop(sepPoolPts (Extra := Extra) w1.st.pool w1.poolList ∗
              (treiberAuth γ w1.st ∗ nodeLinkOwn γ nodeAddr curLink ∗
               sepStackToks γ w1.st.pool w1.stk ∗
               ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
               ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
               codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
               exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (sepPoolPts_extract hmem1 hwf1.pool_nodup) .rfl) ?_
    change iprop((ptsTo64 (Extra := Extra) nodeAddr (.own 1) ((w1.st.pool nodeAddr).getD 0#64) ∗ Wpool1) ∗ _) ⊢ _
    rw [hpool1, Option.getD_some]
    refine wpOneStepModeStop_mode_run_of_tot (m := .div)
      (R := iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                  Wpool1 ∗ treiberAuth γ w1.st ∗ nodeLinkOwn γ nodeAddr curLink ∗
                  sepStackToks γ w1.st.pool w1.stk ∗
                  ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                  ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
                  treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ IH))
      (wpOneStep_str64 (ea := nodeAddr) (old := curLink) (r := r0) (mod4_add halign (by decide))
        (by decide : Arm64.decode 0xF9000023#32 = some (.str .W64 .x3 (.Offset .x1 0#64))) (by decide)
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb3_x1)) ?_ ?_
    · refine Entails.trans (entails_of_ac (show _ =
          iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                (ptsTo64 nodeAddr (.own 1) curLink ∗ Wpool1 ∗ treiberAuth γ w1.st ∗
                 nodeLinkOwn γ nodeAddr curLink ∗ sepStackToks γ w1.st.pool w1.stk ∗
                 ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                 ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
                 regsOwnAt tid rb3 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                 P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords pushPc treiberPushWords))
        (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono
        (codeWords_lookup (addr := pushPc + 12#64) 3 rfl (by bv_omega)) .rfl) .rfl) ?_
      exact entails_of_ac (by ac_rfl)
    · rw [threadContOf_runnable]
      have hread_x3 : rb3.readReg64 .x3 = oldPtr := by
        simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb3_x3
      rw [hread_x3]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((treiberAuth (Extra := Extra) γ w1.st ∗ nodeLinkOwn γ nodeAddr curLink) ∗
                ((Wpool1 ∗ ptsTo64 nodeAddr (.own 1) oldPtr) ∗
                 (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                  sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk ∗
                  codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                  exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                  treiberPermit γ 1 ∗ P nodeAddr ∗ K ∗ IH))) by ac_rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono
        (Entails.trans (treiberAuth_setLink γ w1.st nodeAddr curLink oldPtr) (bupd_fupd (E := E \ N.mask)))
        (Iris.BI.sep_mono (Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim oldPtr) .rfl) Iris.BI.wand_elim_left) .rfl)) ?_
      refine Entails.trans fupd_frame_r ?_
      refine fupd_mono ?_
      have htoks1_eq : sepStackToks (Extra := Extra) γ st1'.pool w1.stk = sepStackToks γ w1.st.pool w1.stk :=
        sepStackToks_congr γ fun a ha => by
          have hne : a ≠ nodeAddr := fun h => hnot_stk1 (h ▸ ha)
          simp [st1', hne]
      rw [← htoks1_eq]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w1'.stk.headD 0#64) w1'.st.cnt) ∗
                 treiberAuth γ w1'.st ∗ sepPoolPts w1'.st.pool w1'.poolList ∗
                 sepStackToks γ w1'.st.pool w1'.stk ∗ ▷ sepPayload P w1'.stk) ∗
                (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                 (exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                  treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K ∗ IH))) by ac_rfl)) ?_
      refine Iris.BI.sep_mono (treiber_close_inv_timeless w1' hwf1') ?_
      -- Step 4 (offset 16): and x4, x2, #0x7ffff
      let rb4 := rb3.writeReg64 (.gpr 4#5) (rb3.x2 &&& 0x7FFFF#64)
      refine step_pure_mode (m := .div) 4 rfl (by bv_omega)
        (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_and_x4_cnt _ rb3) ?_
      -- Step 5 (offset 20): add x4, x4, #1
      let rb5 := rb4.writeReg64 (.gpr 4#5) (rb4.x4 + 1#64)
      refine step_pure_mode (m := .div) 5 rfl (by bv_omega)
        (mod4_add (mod4_add (mod4_add halign (by decide)) (by decide)) (by decide))
        (eval_add_x4_1 _ rb4) ?_
      -- Step 6 (offset 24): orr x4, x4, x1, lsl #16
      let rb6 := rb5.writeReg64 (.gpr 4#5) (rb5.x4 ||| (rb5.x1 <<< 16))
      refine step_pure_mode (m := .div) 6 rfl (by bv_omega)
        (by
          have h24 : pushPc + 12#64 + 4#64 + 4#64 + 4#64 = pushPc + 24#64 := by bv_omega
          rw [h24]; exact mod4_add halign (by decide))
        (eval_orr_x4_x1_lsl16 _ rb5) ?_
      -- Step 7 (offset 28): mov x5, x2
      let rb7 := rb6.writeReg64 (.gpr 5#5) rb6.x2
      refine step_pure_mode (m := .div) 7 rfl (by bv_omega)
        (by
          have h28 : pushPc + 12#64 + 4#64 + 4#64 + 4#64 + 4#64 = pushPc + 28#64 := by bv_omega
          rw [h28]; exact mod4_add halign (by decide))
        (eval_mov_x5_x2 _ rb6) ?_
      have hrb7_x0 : rb7.x0 = headAddr := by
        simp [rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x0]
      have hrb7_x1 : rb7.x1 = nodeAddr := by
        simp [rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x1]
      have hrb7_x2 : rb7.x2 = oldPacked := by
        simp [rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2]
      have hrb7_x5 : rb7.x5 = oldPacked := by
        simp [rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2]
      have hrb7_x4 : rb7.x4 = lfPack nodeAddr (oldCnt + 1) := by
        have h : rb7.x4 = ((oldPacked &&& 0x7FFFF#64) + 1#64) ||| (nodeAddr <<< 16) := by
          simp [rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2, hrb3_x1]
        rw [h, lfPack_and_cnt_mask holdPtr (by omega)]
        exact lfPack_from_parts nodeAddr holdCnt_lt
      -- Step 8 (offset 32): CASAL x2, x4, [x0]
      have hpc32 : pushPc + 12#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = pushPc + 32#64 := by bv_omega
      rw [hpc32]
      refine Entails.trans (entails_of_ac (show _ =
          iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
                (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb7 ∗
                 exclMonAt tid none ∗ treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr oldPtr ∗
                 P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
      refine treiber_step_inv_timeless (m := .div) hsub fun hhead_align2 w2 hwf2 => ?_
      let curPacked := lfPack (w2.stk.headD 0#64) w2.st.cnt
      let rb8 := rb7.writeReg64 (.gpr 2#5) curPacked
      refine wpOneStepModeStop_mode_run_of_tot (m := .div)
        (R := iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                    treiberAuth γ w2.st ∗ sepPoolPts w2.st.pool w2.poolList ∗
                    sepStackToks γ w2.st.pool w2.stk ∗ ▷ sepPayload P w2.stk ∗
                    isTreiberStack N γ headAddr P ∗ treiberPermit γ 1 ∗
                    nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K ∗ IH))
        (wpOneStep_cas64 (ea := headAddr) (old := curPacked) (r := none) (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xC8E2FC04#32 = some (.cas .W64 true true .x2 .x0 .x4)) (by decide)
          (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb7_x0) hhead_align2) ?_ ?_
      · refine Entails.trans (entails_of_ac (show _ =
            iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                  isTreiberStack N γ headAddr P ∗
                  (ptsTo64 headAddr (.own 1) curPacked ∗ treiberAuth γ w2.st ∗
                   sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                   ▷ sepPayload P w2.stk ∗
                   regsOwnAt tid rb7 ∗ exclMonAt tid none ∗ treiberPermit γ 1 ∗
                   nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K ∗ IH)) by ac_rfl)) ?_
        refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords pushPc treiberPushWords))
          (Iris.BI.sep_mono (pers_dup (P := erasedTrace))
            (Iris.BI.sep_mono (pers_dup (P := isTreiberStack N γ headAddr P)) .rfl))) ?_
        refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono
          (codeWords_lookup (addr := pushPc + 32#64) 8 rfl (by bv_omega)) .rfl)
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_mono isTreiberStack_mtCpuLse .rfl) .rfl))) ?_
        exact entails_of_ac (by ac_rfl)
      · rw [threadContOf_runnable]
        have hread_x2 : rb7.readReg64 .x2 = oldPacked := by
          simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb7_x2
        have hread_x4 : rb7.readReg64 .x4 = lfPack nodeAddr (oldCnt + 1) := by
          simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb7_x4
        rw [hread_x2, hread_x4]
        let rb9 := rb8.writeReg64 (.gpr 2#5) (rb8.x2 - rb8.x5)
        have hcal9 : PreservesCalleeRegs rb rb9 :=
          ((((((((hcal0.trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))
        have hrb9_x0 : rb9.x0 = headAddr := by
          simp [rb9, rb8, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb7_x0]
        have hrb9_x1 : rb9.x1 = nodeAddr := by
          simp [rb9, rb8, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb7_x1]
        have hrb9_x2 : rb9.x2 = curPacked - oldPacked := by
          simp [rb9, rb8, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb7_x5]
        by_cases hcas : curPacked == oldPacked
        · -- CAS succeeded: commit push!
          rw [ite_eq_left_iff.mpr (fun h => absurd hcas h)]
          have hcur_eq : curPacked = oldPacked := eq_of_beq hcas
          have hcnt2_lt : w2.st.cnt < 2 ^ 19 := by
            have := hwf2.cnt_le; have : treiberMaxOps = 2 ^ 19 - 1 := rfl; omega
          have ⟨hhead2_eq, hcnt2_eq⟩ : w2.stk.headD 0#64 = oldPtr ∧ w2.st.cnt = oldCnt :=
            lfPack_inj hwf2.head_validPtr holdPtr hcnt2_lt (by omega) hcur_eq
          refine Entails.trans (entails_of_ac (show _ =
              iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberPermit γ 1) ∗
                    (ptsTo64 headAddr (.own 1) (lfPack nodeAddr (oldCnt + 1)) ∗
                     sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                     ▷ sepPayload P w2.stk ∗ nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗
                     codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗ K ∗ IH)) by ac_rfl)) ?_
          refine sep_pure_obs (treiberAuth_permit_bound γ w2.st 1) fun hcnt2_perm => ?_
          refine Entails.trans (entails_of_ac (show _ =
              iprop((treiberAuth (Extra := Extra) γ w2.st ∗ nodeLinkOwn γ nodeAddr oldPtr) ∗
                    (ptsTo64 headAddr (.own 1) (lfPack nodeAddr (oldCnt + 1)) ∗
                     sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                     ▷ sepPayload P w2.stk ∗ treiberPermit γ 1 ∗ P nodeAddr ∗
                     codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗ K ∗ IH)) by ac_rfl)) ?_
          refine sep_pure_obs (treiberAuth_nodeLink_eq γ w2.st nodeAddr oldPtr) fun hpool2 => ?_
          refine Entails.trans (entails_of_ac (show _ =
              iprop((nodeLinkOwn (Extra := Extra) γ nodeAddr oldPtr ∗ sepStackToks γ w2.st.pool w2.stk) ∗
                    (treiberAuth γ w2.st ∗ treiberPermit γ 1 ∗
                     ptsTo64 headAddr (.own 1) (lfPack nodeAddr (oldCnt + 1)) ∗
                     sepPoolPts w2.st.pool w2.poolList ∗ ▷ sepPayload P w2.stk ∗ P nodeAddr ∗
                     codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗ K ∗ IH)) by ac_rfl)) ?_
          refine sep_pure_obs (nodeLinkOwn_sepStackToks_not_mem γ) fun hnot_stk2 => ?_
          have hmem2 : nodeAddr ∈ w2.poolList := (hwf2.pool_iff nodeAddr).mpr (by simp [hpool2])
          have hfresh2 : w2.st.hist (w2.st.cnt + 1) = none :=
            hwf2.hist_none_gt (w2.st.cnt + 1) (Nat.lt_succ_self _)
          let st2' : TreiberAuthState := {
            w2.st with
              cnt := w2.st.cnt + 1
              hist := fun c => if c = w2.st.cnt + 1 then some (nodeAddr, oldPtr) else w2.st.hist c
          }
          let w2' : TreiberInvWitness := ⟨st2', w2.poolList, nodeAddr :: w2.stk⟩
          have hwf2' : TreiberInvWf w2' :=
            ⟨hcnt2_perm, hwf2.pool_nodup, hwf2.pool_iff, hwf2.pool_valid,
             List.nodup_cons.mpr ⟨hnot_stk2, hwf2.stk_nodup⟩,
             fun a ha => by
               rcases List.mem_cons.mp ha with rfl | hr
               · exact hmem2
               · exact hwf2.stk_sub a hr,
             ⟨by rw [hhead2_eq]; exact hpool2, hwf2.stk_links⟩,
             by dsimp [w2', st2']; simp only [↓reduceIte]; rw [hhead2_eq],
             fun c hc => by
               have hne : c ≠ w2.st.cnt + 1 := by dsimp [w2', st2'] at hc; omega
               have hgt : w2.st.cnt < c := by dsimp [w2', st2'] at hc; omega
               simpa [w2', st2', hne] using hwf2.hist_none_gt c hgt⟩
          refine Entails.trans (entails_of_ac (show _ =
              iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberPermit γ 1) ∗
                    (ptsTo64 headAddr (.own 1) (lfPack nodeAddr (oldCnt + 1)) ∗
                     sepPoolPts w2.st.pool w2.poolList ∗
                     nodeLinkOwn γ nodeAddr oldPtr ∗ sepStackToks γ w2.st.pool w2.stk ∗
                     P nodeAddr ∗ ▷ sepPayload P w2.stk ∗
                     codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗ K ∗ IH)) by ac_rfl)) ?_
          refine Entails.trans (Iris.BI.sep_mono
            (Entails.trans (treiberAuth_step_cnt γ w2.st nodeAddr oldPtr hfresh2)
              (bupd_fupd (E := E \ N.mask))) .rfl) ?_
          refine Entails.trans fupd_frame_r ?_
          refine fupd_mono ?_
          have hpack_pay :
              iprop(P nodeAddr ∗ ▷ sepPayload (Extra := Extra) P w2.stk) ⊢
                iprop(▷ sepPayload P w2'.stk) := by
            dsimp [w2', sepPayload]
            exact Entails.trans (Iris.BI.sep_mono Iris.BI.later_intro .rfl) Iris.BI.later_sep.mpr
          have hpack_toks :
              iprop(nodeLinkOwn (Extra := Extra) γ nodeAddr oldPtr ∗ sepStackToks γ w2.st.pool w2.stk) ⊢
                sepStackToks γ w2'.st.pool w2'.stk := by
            dsimp [w2', st2', sepStackToks]
            rw [hpool2, Option.getD_some]
          have hhead_pack : lfPack (w2'.stk.headD 0#64) w2'.st.cnt = lfPack nodeAddr (oldCnt + 1) := by
            dsimp [w2', st2', List.headD]; rw [hcnt2_eq]
          rw [← hhead_pack]
          refine Entails.trans (entails_of_ac (show _ =
              iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w2'.stk.headD 0#64) w2'.st.cnt) ∗
                     treiberAuth γ w2'.st ∗ sepPoolPts w2'.st.pool w2'.poolList ∗
                     (nodeLinkOwn γ nodeAddr oldPtr ∗ sepStackToks γ w2.st.pool w2.stk) ∗
                     (P nodeAddr ∗ ▷ sepPayload P w2.stk)) ∗
                    (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     (exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗ K ∗ IH))) by ac_rfl)) ?_
          refine Iris.BI.sep_mono
            (Entails.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
              (Iris.BI.sep_mono hpack_toks hpack_pay)))) (treiber_close_inv_timeless w2' hwf2')) ?_
          -- Step 9 (offset 36): sub x2, x2, x5 (= 0#64)
          refine step_pure_mode (m := .div) 9 rfl (by bv_omega)
            (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_sub_x2_x5 _ rb8) ?_
          -- Step 10 (offset 40): cbnz x2, -40 (fallthrough -> offset 44)
          refine step_pure_mode (m := .div) 10 rfl (by bv_omega)
            (by
              have h40 : pushPc + 32#64 + 4#64 + 4#64 = pushPc + 40#64 := by bv_omega
              rw [h40]; exact mod4_add halign (by decide))
            (eval_cbnz_x2_m40 _ rb9) ?_
          have hsub0 : rb9.x2 = 0#64 := by rw [hrb9_x2, hcur_eq]; bv_omega
          rw [hsub0, show (0#64 != 0#64) = false by decide,
            ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
          -- Step 11 (offset 44): ret
          refine step_pure_mode (m := .div) 11 rfl (by bv_omega)
            (by
              have h44 : pushPc + 32#64 + 4#64 + 4#64 + 4#64 = pushPc + 44#64 := by bv_omega
              rw [h44]; exact mod4_add halign (by decide))
            (eval_ret _ rb9) ?_
          rw [hcal9.x30_eq, wpModeStop_div]
          have hpost9 : PreservesCalleeRegs rb rb9 ∧ rb9.x0 = headAddr ∧ rb9.x1 = nodeAddr :=
            ⟨hcal9, hrb9_x0, hrb9_x1⟩
          refine Entails.trans (entails_of_ac (show _ =
              iprop((K ∗ regsOwnAt (Extra := Extra) tid rb9 ∗ exclMonAt tid none) ∗
                    (codeWords pushPc treiberPushWords ∗ erasedTrace ∗
                     isTreiberStack N γ headAddr P ∗ IH)) by ac_rfl)) ?_
          refine Entails.trans Iris.BI.sep_elim_left ?_
          refine Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim rb9) .rfl) ?_
          refine Entails.trans Iris.BI.emp_sep.mpr ?_
          refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hpost9) .rfl) ?_
          refine Entails.trans (entails_of_ac (show _ =
              iprop((((⌜PreservesCalleeRegs rb rb9 ∧ rb9.x0 = headAddr ∧ rb9.x1 = nodeAddr⌝ -∗
                       regsOwnAt (Extra := Extra) tid rb9 -∗ exclMonAt tid none -∗
                       wpStop prog stop tid E rb.x30) ∗
                      ⌜PreservesCalleeRegs rb rb9 ∧ rb9.x0 = headAddr ∧ rb9.x1 = nodeAddr⌝) ∗
                     regsOwnAt tid rb9) ∗ exclMonAt tid none) by ac_rfl)) ?_
          exact Entails.trans (Iris.BI.sep_mono (Entails.trans (Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl)
            Iris.BI.wand_elim_left) .rfl) Iris.BI.wand_elim_left
        · -- CAS failed: retry loop via IH!
          rw [ite_eq_right_iff.mpr (fun h => absurd h hcas)]
          have hcur_ne : curPacked ≠ oldPacked := fun h => hcas (beq_iff_eq.mpr h)
          refine Entails.trans (entails_of_ac (show _ =
              iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) curPacked ∗
                     treiberAuth γ w2.st ∗ sepPoolPts w2.st.pool w2.poolList ∗
                     sepStackToks γ w2.st.pool w2.stk ∗ ▷ sepPayload P w2.stk) ∗
                    (codeWords pushPc treiberPushWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
                     (exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                      treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K ∗ IH))) by ac_rfl)) ?_
          refine Entails.trans (Iris.BI.sep_mono (treiber_close_inv_timeless w2 hwf2) ?_) fupd_intro
          -- Step 9 (offset 36): sub x2, x2, x5
          refine step_pure_mode (m := .div) 9 rfl (by bv_omega)
            (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_sub_x2_x5 _ rb8) ?_
          -- Step 10 (offset 40): cbnz x2, -40 (taken -> pushPc!)
          refine step_pure_mode (m := .div) 10 rfl (by bv_omega)
            (by
              have h40 : pushPc + 32#64 + 4#64 + 4#64 = pushPc + 40#64 := by bv_omega
              rw [h40]; exact mod4_add halign (by decide))
            (eval_cbnz_x2_m40 _ rb9) ?_
          rw [hrb9_x2, bne_sub_zero_of_ne hcur_ne, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have hback : pushPc + 32#64 + 4#64 + 4#64 + (-40#64) = pushPc := by bv_omega
          rw [hback]
          have hpack_loop :
              iprop(codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                    regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                    treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K) ⊢ LoopP := by
            refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rb9 ?_
            refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) none ?_
            have hp : PreservesCalleeRegs rb rb9 ∧ rb9.x0 = headAddr ∧ rb9.x1 = nodeAddr :=
              ⟨hcal9, hrb9_x0, hrb9_x1⟩
            refine Entails.trans Iris.BI.emp_sep.mpr ?_
            refine Iris.BI.sep_mono (Iris.BI.pure_intro hp) ?_
            refine Entails.trans (entails_of_ac (show _ =
                iprop(nodeLinkOwn (Extra := Extra) γ nodeAddr oldPtr ∗
                      (codeWords pushPc treiberPushWords ∗ isTreiberStack N γ headAddr P ∗
                       erasedTrace ∗ regsOwnAt tid rb9 ∗ exclMonAt tid none ∗
                       treiberPermit γ 1 ∗ P nodeAddr ∗ K)) by ac_rfl)) ?_
            refine Entails.trans (Iris.BI.sep_mono
              (Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) oldPtr .rfl) .rfl) ?_
            exact entails_of_ac (by ac_rfl)
          refine Entails.trans (entails_of_ac (show _ =
              iprop(IH ∗ (codeWords (Extra := Extra) pushPc treiberPushWords ∗ erasedTrace ∗
                    regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                    treiberPermit γ 1 ∗ nodeLinkOwn γ nodeAddr oldPtr ∗ P nodeAddr ∗ K)) by ac_rfl)) ?_
          rw [wpModeStop_div]
          exact Entails.trans (Iris.BI.sep_mono .rfl hpack_loop) Iris.BI.wand_elim_left

private theorem sep_or_elim {Extra : Nat → Iris.GFunctor} {A B R Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ R) ⊢ Q) (h2 : iprop(B ∗ R) ⊢ Q) :
    iprop((A ∨ B) ∗ R) ⊢ Q :=
  Entails.trans (Iris.BI.sep_mono (Iris.BI.or_elim (Iris.BI.wand_intro h1) (Iris.BI.wand_intro h2)) .rfl)
    Iris.BI.wand_elim_left

private theorem treiberStack_pop_cas {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {headAddr popPc oldPtr oldNext loadedNext : BitVec 64} {oldCnt : Nat}
    {P : BitVec 64 → MtIPropFor Extra}
    {rb rb8 : MachineRegs} {r0 : ExclRes}
    {IH : MtIPropFor Extra}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hcal8 : PreservesCalleeRegs rb rb8)
    (hrb8_x0 : rb8.x0 = headAddr)
    (hrb8_x2 : rb8.x2 = lfPack oldPtr oldCnt)
    (hrb8_x3 : rb8.x3 = oldPtr)
    (hrb8_x4 : rb8.x4 = (BitVec.ofNat 64 oldCnt + 1#64) ||| (loadedNext <<< 16))
    (hrb8_x5 : rb8.x5 = lfPack oldPtr oldCnt)
    (holdPtr : lfValidPtr oldPtr)
    (holdCnt_lt : oldCnt + 1 < 2 ^ 19)
    (hne : oldPtr ≠ 0#64) (hvalid_old : lfValidNode oldPtr)
    (hretry : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x0 = headAddr →
      iprop(IH ∗ codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
            regsOwnAt tid rb' ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
            treiberPermit γ 1 ∗
            (∀ (rb' : MachineRegs) (r' : ExclRes),
              ⌜PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
              ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
               (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
                treiberNodeTok γ rb'.x0 ∗ P rb'.x0)) -∗
              wpStop prog stop tid E rb.x30)) ⊢
        wpStop prog stop tid E popPc) :
    iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
          regsOwnAt tid rb8 ∗ exclMonAt tid r0 ∗ isTreiberStack N γ headAddr P ∗
          (£ 1 : MtIPropFor Extra) ∗ treiberPermit γ 1 ∗
          treiberHistObs γ oldCnt oldPtr oldNext ∗
          (⌜loadedNext = oldNext⌝ ∨ treiberCntLb γ (oldCnt + 1)) ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
             (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
              treiberNodeTok γ rb'.x0 ∗ P rb'.x0)) -∗
            wpStop prog stop tid E rb.x30) ∗ IH) ⊢
      wpStop prog stop tid E (popPc + 36#64) := by
  let oldPacked := lfPack oldPtr oldCnt
  let Obs : MtIPropFor Extra := iprop(⌜loadedNext = oldNext⌝ ∨ treiberCntLb γ (oldCnt + 1))
  let K : MtIPropFor Extra :=
    iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
       (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗ treiberNodeTok γ rb'.x0 ∗ P rb'.x0)) -∗
      wpStop prog stop tid E rb.x30)
  change iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
    regsOwnAt tid rb8 ∗ exclMonAt tid r0 ∗ isTreiberStack N γ headAddr P ∗
    (£ 1 : MtIPropFor Extra) ∗ treiberPermit γ 1 ∗
    treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH) ⊢ _
  refine Entails.trans (entails_of_ac (show _ =
      iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗ (£ 1 : MtIPropFor Extra) ∗
            (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb8 ∗
             exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
             treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH)) by ac_rfl)) ?_
  refine treiber_step_inv_lc (Extra := Extra) hsub fun hhead_align2 w2 hwf2 => ?_
  let curPacked := lfPack (w2.stk.headD 0#64) w2.st.cnt
  let rb9 := rb8.writeReg64 (.gpr 2#5) curPacked
  refine wpOneStepModeStop_mode_run_of_tot (m := .div)
    (R := iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                treiberAuth γ w2.st ∗ sepPoolPts w2.st.pool w2.poolList ∗
                sepStackToks γ w2.st.pool w2.stk ∗ sepPayload P w2.stk ∗
                isTreiberStack N γ headAddr P ∗ treiberPermit γ 1 ∗
                treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH))
    (wpOneStep_cas64 (ea := headAddr) (old := curPacked) (r := r0) (mod4_add halign (by decide))
      (by decide : Arm64.decode 0xC8E2FC04#32 = some (.cas .W64 true true .x2 .x0 .x4)) (by decide)
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb8_x0) hhead_align2) ?_ ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
              isTreiberStack N γ headAddr P ∗
              (ptsTo64 headAddr (.own 1) curPacked ∗ treiberAuth γ w2.st ∗
               sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
               sepPayload P w2.stk ∗
               regsOwnAt tid rb8 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
               treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH)) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords popPc treiberPopWords))
      (Iris.BI.sep_mono (pers_dup (P := erasedTrace))
        (Iris.BI.sep_mono (pers_dup (P := isTreiberStack N γ headAddr P)) .rfl))) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono
      (codeWords_lookup (addr := popPc + 36#64) 9 rfl (by bv_omega)) .rfl)
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_mono isTreiberStack_mtCpuLse .rfl) .rfl))) ?_
    exact entails_of_ac (by ac_rfl)
  · rw [threadContOf_runnable]
    have hread_x2 : rb8.readReg64 .x2 = oldPacked := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb8_x2
    have hread_x4 : rb8.readReg64 .x4 = (BitVec.ofNat 64 oldCnt + 1#64) ||| (loadedNext <<< 16) := by
      simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb8_x4
    rw [hread_x2, hread_x4]
    let rb10 := rb9.writeReg64 (.gpr 2#5) (rb9.x2 - rb9.x5)
    have hcal10 : PreservesCalleeRegs rb rb10 :=
      (hcal8.trans (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))).trans
        (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))
    have hrb10_x0 : rb10.x0 = headAddr := by
      simp [rb10, rb9, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb8_x0]
    have hrb10_x2 : rb10.x2 = curPacked - oldPacked := by
      simp [rb10, rb9, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb8_x5, oldPacked]
    have hrb10_x3 : rb10.x3 = oldPtr := by
      simp [rb10, rb9, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb8_x3]
    by_cases hcas : curPacked == oldPacked
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcas h)]
      have hcur_eq : curPacked = oldPacked := eq_of_beq hcas
      have hcnt2_lt : w2.st.cnt < 2 ^ 19 := by
        have := hwf2.cnt_le; have : treiberMaxOps = 2 ^ 19 - 1 := rfl; omega
      have ⟨hhead2_eq, hcnt2_eq⟩ : w2.stk.headD 0#64 = oldPtr ∧ w2.st.cnt = oldCnt :=
        lfPack_inj hwf2.head_validPtr holdPtr hcnt2_lt (by omega) hcur_eq
      refine Entails.trans (entails_of_ac (show _ =
          iprop(Obs ∗
                (treiberAuth (Extra := Extra) γ w2.st ∗ treiberPermit γ 1 ∗
                 treiberHistObs γ oldCnt oldPtr oldNext ∗
                 ptsTo64 headAddr (.own 1) ((BitVec.ofNat 64 oldCnt + 1#64) ||| (loadedNext <<< 16)) ∗
                 sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                 sepPayload P w2.stk ∗ codeWords popPc treiberPopWords ∗ erasedTrace ∗
                 regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                 K ∗ IH)) by ac_rfl)) ?_
      refine sep_or_elim ?_ ?_
      · refine sep_pure_elim fun hloaded_eq => ?_
        rw [hloaded_eq, lfPack_from_parts oldNext holdCnt_lt]
        refine Entails.trans (entails_of_ac (show _ =
            iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberPermit γ 1) ∗
                  (treiberHistObs γ oldCnt oldPtr oldNext ∗
                   ptsTo64 headAddr (.own 1) (lfPack oldNext (oldCnt + 1)) ∗
                   sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                   sepPayload P w2.stk ∗ codeWords popPc treiberPopWords ∗ erasedTrace ∗
                   regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                   K ∗ IH)) by ac_rfl)) ?_
        refine sep_pure_obs (treiberAuth_permit_bound γ w2.st 1) fun hcnt2_perm => ?_
        refine Entails.trans (entails_of_ac (show _ =
            iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberHistObs γ oldCnt oldPtr oldNext) ∗
                  (treiberPermit γ 1 ∗ ptsTo64 headAddr (.own 1) (lfPack oldNext (oldCnt + 1)) ∗
                   sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                   sepPayload P w2.stk ∗ codeWords popPc treiberPopWords ∗ erasedTrace ∗
                   regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                   K ∗ IH)) by ac_rfl)) ?_
        refine sep_pure_obs (treiberAuth_histObs_eq γ w2.st oldCnt oldPtr oldNext) fun hhist2 => ?_
        have hpair2 : (w2.stk.headD 0#64, w2.stk.tail.headD 0#64) = (oldPtr, oldNext) := by
          have h := hwf2.hist_curr
          rw [hcnt2_eq, hhist2] at h
          exact Option.some.inj h.symm
        rcases hstk2_cases : w2.stk with _ | ⟨hd2, rest2⟩
        · exact absurd (by simpa [hstk2_cases] using hhead2_eq.symm) hne
        · have hhd2 : hd2 = oldPtr := by simpa [hstk2_cases] using hhead2_eq
          have hrest2_head : rest2.headD 0#64 = oldNext := by
            simpa [hstk2_cases] using congrArg Prod.snd hpair2
          have hfresh2 : w2.st.hist (w2.st.cnt + 1) = none :=
            hwf2.hist_none_gt (w2.st.cnt + 1) (Nat.lt_succ_self _)
          let st2' : TreiberAuthState := {
            w2.st with
              cnt := w2.st.cnt + 1
              hist := fun c =>
                if c = w2.st.cnt + 1 then some (rest2.headD 0#64, rest2.tail.headD 0#64)
                else w2.st.hist c
          }
          let w2' : TreiberInvWitness := ⟨st2', w2.poolList, rest2⟩
          have hwf2' : TreiberInvWf w2' :=
            ⟨hcnt2_perm, hwf2.pool_nodup, hwf2.pool_iff, hwf2.pool_valid,
             (List.nodup_cons.mp (hstk2_cases ▸ hwf2.stk_nodup)).2,
             fun a ha => hwf2.stk_sub a (by rw [hstk2_cases]; exact List.mem_cons_of_mem _ ha),
             (hstk2_cases ▸ hwf2.stk_links).2,
             by simp [w2', st2'],
             fun c hc => by
               have hne_c : c ≠ w2.st.cnt + 1 := by dsimp [w2', st2'] at hc; omega
               have hgt_c : w2.st.cnt < c := by dsimp [w2', st2'] at hc; omega
               simpa [w2', st2', hne_c] using hwf2.hist_none_gt c hgt_c⟩
          have hhead_pack2 :
              lfPack (w2'.stk.headD 0#64) w2'.st.cnt = lfPack oldNext (oldCnt + 1) := by
            dsimp [w2', st2']; rw [hrest2_head, hcnt2_eq]
          rw [hhd2, ← hhead_pack2]
          dsimp [sepStackToks, sepPayload]
          refine Entails.trans (entails_of_ac (show _ =
              iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberPermit γ 1) ∗
                    (ptsTo64 headAddr (.own 1) (lfPack (w2'.stk.headD 0#64) w2'.st.cnt) ∗
                     sepPoolPts w2'.st.pool w2'.poolList ∗
                     sepStackToks γ w2'.st.pool w2'.stk ∗ sepPayload P w2'.stk ∗
                     nodeLinkOwn γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ∗ P oldPtr ∗
                     codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb9 ∗
                     exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                     K ∗ IH ∗ treiberHistObs γ oldCnt oldPtr oldNext)) by ac_rfl)) ?_
          refine Entails.trans (Iris.BI.sep_mono
            (Entails.trans (treiberAuth_step_cnt γ w2.st (rest2.headD 0#64) (rest2.tail.headD 0#64) hfresh2)
              (bupd_fupd (E := E \ N.mask))) .rfl) ?_
          refine Entails.trans fupd_frame_r (fupd_mono ?_)
          refine Entails.trans (entails_of_ac (show _ =
              iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w2'.stk.headD 0#64) w2'.st.cnt) ∗
                     treiberAuth γ w2'.st ∗ sepPoolPts w2'.st.pool w2'.poolList ∗
                     sepStackToks γ w2'.st.pool w2'.stk ∗ sepPayload P w2'.stk) ∗
                    (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb9 ∗
                     (exclMonAt tid none ∗ nodeLinkOwn γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ∗
                      P oldPtr ∗ K ∗ isTreiberStack N γ headAddr P ∗ IH ∗
                      treiberHistObs γ oldCnt oldPtr oldNext))) by ac_rfl)) ?_
          refine Iris.BI.sep_mono (treiber_close_inv_now w2' hwf2') ?_
          rw [← wpModeStop_div]
          -- Step 10 (offset 40): sub x2, x2, x5 (= 0#64)
          refine step_pure_mode (m := .div) 10 rfl (by bv_omega)
            (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_sub_x2_x5 _ rb9) ?_
          -- Step 11 (offset 44): cbnz x2, -44 (fallthrough -> offset 48)
          refine step_pure_mode (m := .div) 11 rfl (by bv_omega)
            (by
              have h44 : popPc + 36#64 + 4#64 + 4#64 = popPc + 44#64 := by bv_omega
              rw [h44]; exact mod4_add halign (by decide))
            (eval_cbnz_x2_m44 _ rb10) ?_
          have hsub0 : rb10.x2 = 0#64 := by rw [hrb10_x2, hcur_eq]; bv_omega
          rw [hsub0, show (0#64 != 0#64) = false by decide,
            ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
          -- Step 12 (offset 48): mov x0, x3
          let rb11 := rb10.writeReg64 (.gpr 0#5) rb10.x3
          have hcal11 : PreservesCalleeRegs rb rb11 :=
            hcal10.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
          have hx0_11 : rb11.x0 = oldPtr := by
            simp [rb11, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb10_x3]
          refine step_pure_mode (m := .div) 12 rfl (by bv_omega)
            (by
              have h48 : popPc + 36#64 + 4#64 + 4#64 + 4#64 = popPc + 48#64 := by bv_omega
              rw [h48]; exact mod4_add halign (by decide))
            (eval_mov_x0_x3 _ rb10) ?_
          -- Step 13 (offset 52): ret
          refine step_pure_mode (m := .div) 13 rfl (by bv_omega)
            (by
              have h52 : popPc + 36#64 + 4#64 + 4#64 + 4#64 + 4#64 = popPc + 52#64 := by bv_omega
              rw [h52]; exact mod4_add halign (by decide))
            (eval_ret _ rb11) ?_
          rw [hcal11.x30_eq, wpModeStop_div]
          have hres_pop :
              iprop(nodeLinkOwn (Extra := Extra) γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ∗ P oldPtr) ⊢
                iprop((⌜rb11.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
                      (⌜rb11.x0 ≠ 0#64 ∧ lfValidNode rb11.x0⌝ ∗
                       treiberNodeTok γ rb11.x0 ∗ P rb11.x0)) := by
            rw [hx0_11]
            have htok : nodeLinkOwn (Extra := Extra) γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ⊢
                treiberNodeTok γ oldPtr :=
              Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) ((w2.st.pool oldPtr).getD 0#64) .rfl
            have hp : oldPtr ≠ 0#64 ∧ lfValidNode oldPtr := ⟨hne, hvalid_old⟩
            refine Entails.trans Iris.BI.emp_sep.mpr ?_
            refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hp) (Iris.BI.sep_mono htok .rfl)) ?_
            exact Iris.BI.or_intro_r
          refine Entails.trans (entails_of_ac (show _ =
              iprop((K ∗ regsOwnAt (Extra := Extra) tid rb11 ∗ exclMonAt tid none ∗
                     (nodeLinkOwn γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ∗ P oldPtr)) ∗
                    (codeWords popPc treiberPopWords ∗ erasedTrace ∗
                     isTreiberStack N γ headAddr P ∗ IH ∗
                     treiberHistObs γ oldCnt oldPtr oldNext)) by ac_rfl)) ?_
          refine Entails.trans Iris.BI.sep_elim_left ?_
          refine Entails.trans (Iris.BI.sep_mono
            (Entails.trans (Iris.BI.forall_elim rb11) (Iris.BI.forall_elim none)) .rfl) ?_
          refine Entails.trans Iris.BI.emp_sep.mpr ?_
          refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hcal11) .rfl) ?_
          refine Entails.trans (entails_of_ac (show _ =
              iprop(((((⌜PreservesCalleeRegs rb rb11⌝ -∗
                        regsOwnAt (Extra := Extra) tid rb11 -∗ exclMonAt tid none -∗
                        ((⌜rb11.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
                         (⌜rb11.x0 ≠ 0#64 ∧ lfValidNode rb11.x0⌝ ∗
                          treiberNodeTok γ rb11.x0 ∗ P rb11.x0)) -∗
                        wpStop prog stop tid E rb.x30) ∗
                       ⌜PreservesCalleeRegs rb rb11⌝) ∗
                      regsOwnAt tid rb11) ∗ exclMonAt tid none) ∗
                    (nodeLinkOwn γ oldPtr ((w2.st.pool oldPtr).getD 0#64) ∗ P oldPtr)) by ac_rfl)) ?_
          exact Entails.trans (Iris.BI.sep_mono
            (Entails.trans (Iris.BI.sep_mono
              (Entails.trans (Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl) Iris.BI.wand_elim_left)
              .rfl) Iris.BI.wand_elim_left) hres_pop) Iris.BI.wand_elim_left
      · refine Entails.trans (entails_of_ac (show _ =
            iprop((treiberAuth (Extra := Extra) γ w2.st ∗ treiberCntLb γ (oldCnt + 1)) ∗
                  (treiberPermit γ 1 ∗ treiberHistObs γ oldCnt oldPtr oldNext ∗
                   ptsTo64 headAddr (.own 1) ((BitVec.ofNat 64 oldCnt + 1#64) ||| (loadedNext <<< 16)) ∗
                   sepPoolPts w2.st.pool w2.poolList ∗ sepStackToks γ w2.st.pool w2.stk ∗
                   sepPayload P w2.stk ∗ codeWords popPc treiberPopWords ∗ erasedTrace ∗
                   regsOwnAt tid rb9 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                   K ∗ IH)) by ac_rfl)) ?_
        refine sep_pure_obs (treiberAuth_cntLb_le γ w2.st (oldCnt + 1)) fun hge2 => ?_
        exact False.elim (by omega)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcas)]
      have hcur_ne : curPacked ≠ oldPacked := fun h => hcas (beq_iff_eq.mpr h)
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) curPacked ∗
                 treiberAuth γ w2.st ∗ sepPoolPts w2.st.pool w2.poolList ∗
                 sepStackToks γ w2.st.pool w2.stk ∗ sepPayload P w2.stk) ∗
                (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb9 ∗
                 (exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                  treiberPermit γ 1 ∗ K ∗ IH ∗
                  treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs))) by ac_rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono (treiber_close_inv_now w2 hwf2) ?_) fupd_intro
      rw [← wpModeStop_div]
      -- Step 10 (offset 40): sub x2, x2, x5
      refine step_pure_mode (m := .div) 10 rfl (by bv_omega)
        (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_sub_x2_x5 _ rb9) ?_
      -- Step 11 (offset 44): cbnz x2, -44 (taken -> popPc!)
      refine step_pure_mode (m := .div) 11 rfl (by bv_omega)
        (by
          have h44 : popPc + 36#64 + 4#64 + 4#64 = popPc + 44#64 := by bv_omega
          rw [h44]; exact mod4_add halign (by decide))
        (eval_cbnz_x2_m44 _ rb10) ?_
      rw [hrb10_x2, bne_sub_zero_of_ne hcur_ne, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hback : popPc + 36#64 + 4#64 + 4#64 + (-44#64) = popPc := by bv_omega
      rw [hback, wpModeStop_div]
      refine Entails.trans (entails_of_ac (show _ =
          iprop((IH ∗ codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                 regsOwnAt tid rb10 ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                 treiberPermit γ 1 ∗ K) ∗
                (treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs)) by ac_rfl)) ?_
      exact Entails.trans Iris.BI.sep_elim_left (hretry rb10 hcal10 hrb10_x0)

/-- `.div`-mode specification of `treiberPopWords`: lock-free tagged 64-bit CAS pop from
    the stack at `headAddr`. Takes `treiberPermit γ 1`, preserves `PreservesCalleeRegs`, and
    returns in `X0`:
    - `0#64` (empty stack), returning the unused `treiberPermit γ 1`; or
    - a valid node address `x0 ≠ 0#64` (`lfValidNode x0`), consuming `treiberPermit γ 1` and
      delivering `treiberNodeTok γ x0 ∗ P x0` directly (with `▷` automatically stripped via
      minted `£ 1` credits for arbitrary, possibly non-timeless `P`). -/
public theorem treiberStack_pop {Extra : Nat → Iris.GFunctor}
    [InConstG Extra TreiberGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {headAddr popPc : BitVec 64} {P : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = headAddr) :
    iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗
          isTreiberStack N γ headAddr P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberPermit γ 1 ∗
          (∀ (rb' : MachineRegs) (r' : ExclRes),
            ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
            ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
             (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
              treiberNodeTok γ rb'.x0 ∗ P rb'.x0)) -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E popPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (rb' : MachineRegs) (r' : ExclRes),
      ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid r' -∗
      ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
       (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗ treiberNodeTok γ rb'.x0 ∗ P rb'.x0)) -∗
      wpStop prog stop tid E rb.x30)
  let LoopP : MtIPropFor Extra :=
    iprop(∃ (rb0 : MachineRegs) (r0 : ExclRes),
      ⌜PreservesCalleeRegs rb rb0 ∧ rb0.x0 = headAddr⌝ ∗
      codeWords popPc treiberPopWords ∗ isTreiberStack N γ headAddr P ∗ erasedTrace ∗
      regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ K)
  have hentry :
      iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗
            isTreiberStack N γ headAddr P ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberPermit γ 1 ∗ K) ⊢ LoopP := by
    refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rb ?_
    refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) r ?_
    have hinit : PreservesCalleeRegs rb rb ∧ rb.x0 = headAddr :=
      ⟨PreservesCalleeRegs.refl rb, hx0⟩
    refine Entails.trans Iris.BI.emp_sep.mpr ?_
    exact Iris.BI.sep_mono (Iris.BI.pure_intro hinit) .rfl
  change iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗
    isTreiberStack N γ headAddr P ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberPermit γ 1 ∗ K) ⊢ _
  refine Entails.trans hentry (wpStop_loeb_at ?_)
  let IH : MtIPropFor Extra := iprop(LoopP -∗ wpStop prog stop tid E popPc)
  change iprop(▷ IH ∗ LoopP) ⊢ wpStop prog stop tid E popPc
  refine Entails.trans Iris.BI.sep_comm.mp ?_
  refine sep_exists_elim fun rb0 => sep_exists_elim fun r0 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop(⌜PreservesCalleeRegs rb rb0 ∧ rb0.x0 = headAddr⌝ ∗
            (isTreiberStack (Extra := Extra) N γ headAddr P ∗
             (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb0 ∗
              exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ K ∗ ▷ IH))) by ac_rfl)) ?_
  refine sep_pure_elim fun ⟨hcal0, hx0_0⟩ => ?_
  -- Step 0 (offset 0): LDAR x2, [x0] (strips ▷ IH and mints £ 1 for CASAL)
  rw [← wpModeStop_div]
  refine treiber_step_inv_timeless (Extra := Extra) (m := .div) hsub fun hhead_align w0 hwf0 => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((treiberAuth (Extra := Extra) γ w0.st ∗ treiberPermit γ 1) ∗
            (ptsTo64 headAddr (.own 1) (lfPack (w0.stk.headD 0#64) w0.st.cnt) ∗
             sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
             ▷ sepPayload P w0.stk ∗ isTreiberStack N γ headAddr P ∗
             codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb0 ∗
             exclMonAt tid r0 ∗ K ∗ ▷ IH)) by ac_rfl)) ?_
  refine sep_pure_obs (treiberAuth_permit_bound γ w0.st 1) fun hcnt0_perm => ?_
  let oldPtr := w0.stk.headD 0#64
  let oldCnt := w0.st.cnt
  let oldNext := w0.stk.tail.headD 0#64
  let oldPacked := lfPack oldPtr oldCnt
  have holdPtr : lfValidPtr oldPtr := hwf0.head_validPtr
  have holdNext : lfValidPtr oldNext := hwf0.tail_head_validPtr
  have holdCnt_lt : oldCnt + 1 < 2 ^ 19 := by
    have : treiberMaxOps = 2 ^ 19 - 1 := rfl; omega
  let rb1 := rb0.writeReg64 (.gpr 2#5) oldPacked
  refine wpOneStepModeStop_div_run_later_of_tot (L := IH)
    (R := iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                treiberAuth γ w0.st ∗ sepPoolPts w0.st.pool w0.poolList ∗
                sepStackToks γ w0.st.pool w0.stk ∗ ▷ sepPayload P w0.stk ∗
                isTreiberStack N γ headAddr P ∗ exclMonAt tid r0 ∗
                treiberPermit γ 1 ∗ K))
    (wpOneStep_ldar64 (ea := headAddr) (dq := .own 1) (v := oldPacked) halign
      (by decide : Arm64.decode 0xC8DFFC02#32 = some (.ldarStlr .W64 true .x0 .x2))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0_0) hhead_align) ?_ ?_
  · refine Entails.trans (entails_of_ac (show _ =
        iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
              (ptsTo64 headAddr (.own 1) oldPacked ∗ treiberAuth γ w0.st ∗
               sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
               ▷ sepPayload P w0.stk ∗ isTreiberStack N γ headAddr P ∗
               regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ K ∗ ▷ IH)) by ac_rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords popPc treiberPopWords))
      (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
    refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono
      (codeWords_lookup (addr := popPc) 0 rfl (by simp)) .rfl) .rfl) ?_
    exact entails_of_ac (by ac_rfl)
  · rw [threadContOf_runnable]
    let rb2 := rb1.writeReg64 (.gpr 3#5) (rb1.x2 >>> 16)
    let rb3 := rb2.writeReg64 (.gpr 3#5) (rb2.x3 &&& 0xFFFFFFFFFFFFFFF8#64)
    have hrb3_x0 : rb3.x0 = headAddr := by
      simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hx0_0]
    have hrb3_x2 : rb3.x2 = oldPacked := by
      simp [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hrb3_x3 : rb3.x3 = oldPtr := by
      have h : rb3.x3 = lfUnpackPtr oldPacked := by
        simp [rb3, rb2, rb1, lfUnpackPtr, MachineRegs.writeReg64, MachineRegs.writeGpr]
      rw [h]; exact lfUnpackPtr_lfPack holdPtr.1 holdPtr.2
    have hcal3 : PreservesCalleeRegs rb rb3 :=
      ((hcal0.trans
        (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inl rfl)))).trans
        (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))).trans
        (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inl rfl))))
    by_cases hempty : oldPtr = 0#64
    · -- Fast empty path: return 0#64 and unused treiberPermit γ 1
      refine Entails.trans (entails_of_ac (show _ =
          iprop((£ 1 : MtIPropFor Extra) ∗
                ((ptsTo64 headAddr (.own 1) oldPacked ∗ treiberAuth γ w0.st ∗
                  sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
                  ▷ sepPayload P w0.stk) ∗
                 (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                  (isTreiberStack N γ headAddr P ∗ exclMonAt tid r0 ∗
                   treiberPermit γ 1 ∗ K ∗ IH)))) by ac_rfl)) ?_
      refine Entails.trans Iris.BI.sep_elim_right ?_
      refine Entails.trans (Iris.BI.sep_mono (treiber_close_inv_timeless w0 hwf0) ?_) fupd_intro
      -- Step 1 (offset 4): lsr x3, x2, #16
      refine step_pure_mode (m := .div) 1 rfl rfl (mod4_add halign (by decide)) (eval_lsr_x3_16 _ rb1) ?_
      -- Step 2 (offset 8): and x3, x3, #~7
      refine step_pure_mode (m := .div) 2 rfl (by bv_omega)
        (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_and_x3_align8 _ rb2) ?_
      -- Step 3 (offset 12): cbz x3, +36 (taken -> offset 48)
      refine step_pure_mode (m := .div) 3 rfl (by bv_omega)
        (mod4_add (mod4_add (mod4_add halign (by decide)) (by decide)) (by decide))
        (eval_cbz_x3_36 _ rb3) ?_
      rw [hrb3_x3, hempty, show (0#64 == 0#64) = true by decide,
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      -- Step 12 (offset 48): mov x0, x3
      let rb_ret := rb3.writeReg64 (.gpr 0#5) rb3.x3
      have hcal_ret : PreservesCalleeRegs rb rb_ret :=
        hcal3.trans (preservesCalleeRegs_writeReg64_caller (Or.inl rfl))
      have hx0_ret : rb_ret.x0 = 0#64 := by
        simp [rb_ret, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x3, hempty]
      refine step_pure_mode (m := .div) 12 rfl (by bv_omega)
        (by
          have h48 : popPc + 4#64 + 4#64 + 4#64 + 36#64 = popPc + 48#64 := by bv_omega
          rw [h48]; exact mod4_add halign (by decide))
        (eval_mov_x0_x3 _ rb3) ?_
      -- Step 13 (offset 52): ret
      refine step_pure_mode (m := .div) 13 rfl (by bv_omega)
        (by
          have h52 : popPc + 4#64 + 4#64 + 4#64 + 36#64 + 4#64 = popPc + 52#64 := by bv_omega
          rw [h52]; exact mod4_add halign (by decide))
        (eval_ret _ rb_ret) ?_
      rw [hcal_ret.x30_eq, wpModeStop_div]
      have hres_empty :
          treiberPermit (Extra := Extra) γ 1 ⊢
            iprop((⌜rb_ret.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
                  (⌜rb_ret.x0 ≠ 0#64 ∧ lfValidNode rb_ret.x0⌝ ∗
                   treiberNodeTok γ rb_ret.x0 ∗ P rb_ret.x0)) :=
        Entails.trans Iris.BI.emp_sep.mpr
          (Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hx0_ret) .rfl) Iris.BI.or_intro_l)
      refine Entails.trans (entails_of_ac (show _ =
          iprop((K ∗ regsOwnAt (Extra := Extra) tid rb_ret ∗ exclMonAt tid r0 ∗ treiberPermit γ 1) ∗
                (codeWords popPc treiberPopWords ∗ erasedTrace ∗
                 isTreiberStack N γ headAddr P ∗ IH)) by ac_rfl)) ?_
      refine Entails.trans Iris.BI.sep_elim_left ?_
      refine Entails.trans (Iris.BI.sep_mono
        (Entails.trans (Iris.BI.forall_elim rb_ret) (Iris.BI.forall_elim r0)) .rfl) ?_
      refine Entails.trans Iris.BI.emp_sep.mpr ?_
      refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hcal_ret) .rfl) ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop(((((⌜PreservesCalleeRegs rb rb_ret⌝ -∗
                    regsOwnAt (Extra := Extra) tid rb_ret -∗ exclMonAt tid r0 -∗
                    ((⌜rb_ret.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
                     (⌜rb_ret.x0 ≠ 0#64 ∧ lfValidNode rb_ret.x0⌝ ∗
                      treiberNodeTok γ rb_ret.x0 ∗ P rb_ret.x0)) -∗
                    wpStop prog stop tid E rb.x30) ∗
                   ⌜PreservesCalleeRegs rb rb_ret⌝) ∗
                  regsOwnAt tid rb_ret) ∗ exclMonAt tid r0) ∗ treiberPermit γ 1) by ac_rfl)) ?_
      exact Entails.trans (Iris.BI.sep_mono
        (Entails.trans (Iris.BI.sep_mono
          (Entails.trans (Iris.BI.sep_mono Iris.BI.wand_elim_left .rfl) Iris.BI.wand_elim_left)
          .rfl) Iris.BI.wand_elim_left) hres_empty) Iris.BI.wand_elim_left
    · -- Non-empty path: record persistent observations on oldPtr and oldCnt
      have hmem0 : oldPtr ∈ w0.poolList := by
        cases hstk0 : w0.stk with
        | nil => exact absurd (by simp [oldPtr, hstk0]) hempty
        | cons a rest =>
          have ha : a = oldPtr := by simp [oldPtr, hstk0]
          exact hwf0.stk_sub oldPtr (by simp [hstk0, ha])
      have hvalid_old : lfValidNode oldPtr := hwf0.pool_valid oldPtr hmem0
      have hpool_some0 : (w0.st.pool oldPtr).isSome = true := (hwf0.pool_iff oldPtr).mp hmem0
      refine Entails.trans (entails_of_ac (show _ =
          iprop(treiberAuth (Extra := Extra) γ w0.st ∗
                (ptsTo64 headAddr (.own 1) oldPacked ∗ sepPoolPts w0.st.pool w0.poolList ∗
                 sepStackToks γ w0.st.pool w0.stk ∗ ▷ sepPayload P w0.stk ∗
                 codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                 (£ 1 : MtIPropFor Extra) ∗ isTreiberStack N γ headAddr P ∗
                 exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ K ∗ IH)) by ac_rfl)) ?_
      have hobs_all :
          treiberAuth (Extra := Extra) γ w0.st ⊢
            |={E \ N.mask, E \ N.mask}=>
              iprop(treiberAuth γ w0.st ∗ treiberPoolMem γ oldPtr ∗
                    treiberCntLb γ oldCnt ∗ treiberHistObs γ oldCnt oldPtr oldNext) := by
        refine Entails.trans (Entails.trans (treiberAuth_obs_pool γ w0.st hpool_some0 hwf0.cnt_le)
          (bupd_fupd (E := E \ N.mask))) (fupd_elim ?_)
        refine Entails.trans (Iris.BI.sep_mono
          (Entails.trans (treiberAuth_obs_cntLb γ w0.st (Nat.le_refl _) hwf0.cnt_le)
            (bupd_fupd (E := E \ N.mask))) .rfl) ?_
        refine Entails.trans fupd_frame_r (fupd_elim ?_)
        refine Entails.trans (entails_of_ac (show _ =
            iprop(treiberAuth (Extra := Extra) γ w0.st ∗
                  (treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt)) by ac_rfl)) ?_
        refine Entails.trans (Iris.BI.sep_mono
          (Entails.trans (treiberAuth_obs_hist γ w0.st hwf0.hist_curr hwf0.cnt_le)
            (bupd_fupd (E := E \ N.mask))) .rfl) ?_
        exact Entails.trans fupd_frame_r (fupd_mono (entails_of_ac (by ac_rfl)))
      refine Entails.trans (Iris.BI.sep_mono hobs_all .rfl) ?_
      refine Entails.trans fupd_frame_r (fupd_mono ?_)
      refine Entails.trans (entails_of_ac (show _ =
          iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) oldPacked ∗ treiberAuth γ w0.st ∗
                 sepPoolPts w0.st.pool w0.poolList ∗ sepStackToks γ w0.st.pool w0.stk ∗
                 ▷ sepPayload P w0.stk) ∗
                (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
                 ((£ 1 : MtIPropFor Extra) ∗ isTreiberStack N γ headAddr P ∗
                  exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                  treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt ∗
                  treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH))) by ac_rfl)) ?_
      refine Iris.BI.sep_mono (treiber_close_inv_timeless w0 hwf0) ?_
      -- Step 1 (offset 4): lsr x3, x2, #16
      refine step_pure_mode (m := .div) 1 rfl rfl (mod4_add halign (by decide)) (eval_lsr_x3_16 _ rb1) ?_
      -- Step 2 (offset 8): and x3, x3, #~7
      refine step_pure_mode (m := .div) 2 rfl (by bv_omega)
        (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_and_x3_align8 _ rb2) ?_
      -- Step 3 (offset 12): cbz x3, +36 (fallthrough -> offset 16)
      refine step_pure_mode (m := .div) 3 rfl (by bv_omega)
        (mod4_add (mod4_add (mod4_add halign (by decide)) (by decide)) (by decide))
        (eval_cbz_x3_36 _ rb3) ?_
      have hbeq_false : (oldPtr == 0#64) = false := beq_false_of_ne hempty
      rw [hrb3_x3, hbeq_false, ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      -- Step 4 (offset 16): LDR x4, [x3]
      have hpc16 : popPc + 4#64 + 4#64 + 4#64 + 4#64 = popPc + 16#64 := by bv_omega
      rw [hpc16]
      refine Entails.trans (entails_of_ac (show _ =
          iprop(isTreiberStack (Extra := Extra) N γ headAddr P ∗
                (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                 (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                 treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt ∗
                 treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH)) by ac_rfl)) ?_
      refine treiber_step_inv_timeless (Extra := Extra) (m := .div) hsub fun _ w1 hwf1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((treiberAuth (Extra := Extra) γ w1.st ∗ treiberPoolMem γ oldPtr) ∗
                (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                 sepPoolPts w1.st.pool w1.poolList ∗ sepStackToks γ w1.st.pool w1.stk ∗
                 ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
                 codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                 (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                 treiberCntLb γ oldCnt ∗ treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH)) by ac_rfl)) ?_
      refine sep_pure_obs (treiberAuth_poolMem_some γ w1.st oldPtr) fun hpool_some1 => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((treiberAuth (Extra := Extra) γ w1.st ∗ treiberCntLb γ oldCnt) ∗
                (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                 sepPoolPts w1.st.pool w1.poolList ∗ sepStackToks γ w1.st.pool w1.stk ∗
                 ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
                 codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                 (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                 treiberPoolMem γ oldPtr ∗ treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH)) by ac_rfl)) ?_
      refine sep_pure_obs (treiberAuth_cntLb_le γ w1.st oldCnt) fun hcnt1_ge => ?_
      refine Entails.trans (entails_of_ac (show _ =
          iprop((treiberAuth (Extra := Extra) γ w1.st ∗ treiberHistObs γ oldCnt oldPtr oldNext) ∗
                (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                 sepPoolPts w1.st.pool w1.poolList ∗ sepStackToks γ w1.st.pool w1.stk ∗
                 ▷ sepPayload P w1.stk ∗ isTreiberStack N γ headAddr P ∗
                 codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb3 ∗
                 (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                 treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt ∗ K ∗ IH)) by ac_rfl)) ?_
      refine sep_pure_obs (treiberAuth_histObs_eq γ w1.st oldCnt oldPtr oldNext) fun hhist1 => ?_
      have hmem1 : oldPtr ∈ w1.poolList := (hwf1.pool_iff oldPtr).mpr hpool_some1
      let loadedNext := (w1.st.pool oldPtr).getD 0#64
      have hpool1_eq : w1.st.pool oldPtr = some loadedNext := by
        cases hp : w1.st.pool oldPtr with
        | none => simp [hp] at hpool_some1
        | some v => simp [loadedNext, hp]
      have hpool1_restore : (fun x => if x = oldPtr then some loadedNext else w1.st.pool x) = w1.st.pool := by
        funext x; by_cases hx : x = oldPtr
        · subst hx; simpa using hpool1_eq.symm
        · simp [hx]
      let Wpool1 : MtIPropFor Extra :=
        iprop(∀ v' : BitVec 64, ptsTo64 oldPtr (.own 1) v' -∗
          sepPoolPts (fun x => if x = oldPtr then some v' else w1.st.pool x) w1.poolList)
      refine Entails.trans (entails_of_ac (show _ =
          iprop(sepPoolPts (Extra := Extra) w1.st.pool w1.poolList ∗
                (treiberAuth γ w1.st ∗ ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                 sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk ∗
                 isTreiberStack N γ headAddr P ∗ codeWords popPc treiberPopWords ∗ erasedTrace ∗
                 regsOwnAt tid rb3 ∗ (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗
                 treiberPermit γ 1 ∗ treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt ∗
                 treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH)) by ac_rfl)) ?_
      refine Entails.trans (Iris.BI.sep_mono (sepPoolPts_extract hmem1 hwf1.pool_nodup) .rfl) ?_
      change iprop((ptsTo64 (Extra := Extra) oldPtr (.own 1) loadedNext ∗ Wpool1) ∗ _) ⊢ _
      let rb4 := rb3.writeReg64 (.gpr 4#5) loadedNext
      refine wpOneStepModeStop_mode_run_of_tot (m := .div)
        (R := iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                    Wpool1 ∗ treiberAuth γ w1.st ∗
                    ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                    sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk ∗
                    isTreiberStack N γ headAddr P ∗ (£ 1 : MtIPropFor Extra) ∗
                    exclMonAt tid r0 ∗ treiberPermit γ 1 ∗ treiberPoolMem γ oldPtr ∗
                    treiberCntLb γ oldCnt ∗ treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH))
        (wpOneStep_ldr64 (ea := oldPtr) (dq := .own 1) (v := loadedNext) (mod4_add halign (by decide))
          (by decide : Arm64.decode 0xF9400064#32 = some (.ldr .W64 .W64 false .x4 (.Offset .x3 0#64))) (by decide)
          (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hrb3_x3)) ?_ ?_
      · refine Entails.trans (entails_of_ac (show _ =
            iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                  (ptsTo64 oldPtr (.own 1) loadedNext ∗ Wpool1 ∗ treiberAuth γ w1.st ∗
                   ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                   sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk ∗
                   isTreiberStack N γ headAddr P ∗ regsOwnAt tid rb3 ∗
                   (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                   treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt ∗
                   treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH)) by ac_rfl)) ?_
        refine Entails.trans (Iris.BI.sep_mono (pers_dup (P := codeWords popPc treiberPopWords))
          (Iris.BI.sep_mono (pers_dup (P := erasedTrace)) .rfl)) ?_
        refine Entails.trans (Iris.BI.sep_mono (Iris.BI.sep_mono
          (codeWords_lookup (addr := popPc + 16#64) 4 rfl (by bv_omega)) .rfl) .rfl) ?_
        exact entails_of_ac (by ac_rfl)
      · rw [threadContOf_runnable]
        let Obs : MtIPropFor Extra := iprop(⌜loadedNext = oldNext⌝ ∨ treiberCntLb γ (oldCnt + 1))
        have hmk_obs :
            treiberAuth (Extra := Extra) γ w1.st ⊢
              |={E \ N.mask, E \ N.mask}=> iprop(treiberAuth γ w1.st ∗ Obs) := by
          by_cases hcnt_eq1 : w1.st.cnt = oldCnt
          · have hpair : (w1.stk.headD 0#64, w1.stk.tail.headD 0#64) = (oldPtr, oldNext) := by
              have h1 := hwf1.hist_curr
              rw [hcnt_eq1, hhist1] at h1
              exact Option.some.inj h1.symm
            have hloaded_eq : loadedNext = oldNext := by
              cases hstk1 : w1.stk with
              | nil =>
                have : (0#64 : BitVec 64) = oldPtr := by simpa [hstk1] using congrArg Prod.fst hpair
                exact absurd this.symm hempty
              | cons hd rest1 =>
                have hhd : hd = oldPtr := by simpa [hstk1] using congrArg Prod.fst hpair
                have hrest : rest1.headD 0#64 = oldNext := by simpa [hstk1] using congrArg Prod.snd hpair
                have hlink := hwf1.stk_links
                rw [hstk1, hhd] at hlink
                have : w1.st.pool oldPtr = some oldNext := hrest ▸ hlink.1
                simp [loadedNext, this]
            refine Entails.trans Iris.BI.sep_emp.mpr ?_
            refine Entails.trans (Iris.BI.sep_mono .rfl
              (Entails.trans (Iris.BI.pure_intro hloaded_eq) Iris.BI.or_intro_l)) fupd_intro
          · refine Entails.trans (treiberAuth_obs_cntLb γ w1.st (c := oldCnt + 1) (by omega) hwf1.cnt_le) ?_
            refine Entails.trans (bupd_fupd (E := E \ N.mask)) (fupd_mono ?_)
            exact Iris.BI.sep_mono .rfl Iris.BI.or_intro_r
        have hrestore_pool :
            iprop(Wpool1 ∗ ptsTo64 (Extra := Extra) oldPtr (.own 1) loadedNext) ⊢
              sepPoolPts w1.st.pool w1.poolList := by
          refine Entails.trans (Iris.BI.sep_mono (Iris.BI.forall_elim loadedNext) .rfl) ?_
          conv => rhs; rw [← hpool1_restore]
          exact Iris.BI.wand_elim_left
        refine Entails.trans (entails_of_ac (show _ =
            iprop(treiberAuth (Extra := Extra) γ w1.st ∗
                  (Wpool1 ∗ ptsTo64 oldPtr (.own 1) loadedNext) ∗
                  (ptsTo64 headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                   sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk ∗
                   codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
                   (£ 1 : MtIPropFor Extra) ∗ isTreiberStack N γ headAddr P ∗
                   exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                   treiberHistObs γ oldCnt oldPtr oldNext ∗ K ∗ IH ∗
                   treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt)) by ac_rfl)) ?_
        refine Entails.trans (Iris.BI.sep_mono hmk_obs (Iris.BI.sep_mono hrestore_pool .rfl)) ?_
        refine Entails.trans fupd_frame_r (fupd_mono ?_)
        refine Entails.trans (entails_of_ac (show _ =
            iprop((ptsTo64 (Extra := Extra) headAddr (.own 1) (lfPack (w1.stk.headD 0#64) w1.st.cnt) ∗
                   treiberAuth γ w1.st ∗ sepPoolPts w1.st.pool w1.poolList ∗
                   sepStackToks γ w1.st.pool w1.stk ∗ ▷ sepPayload P w1.stk) ∗
                  (codeWords popPc treiberPopWords ∗ erasedTrace ∗ regsOwnAt tid rb4 ∗
                   ((£ 1 : MtIPropFor Extra) ∗ isTreiberStack N γ headAddr P ∗
                    exclMonAt tid r0 ∗ treiberPermit γ 1 ∗
                    treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH ∗
                    treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt))) by ac_rfl)) ?_
        refine Iris.BI.sep_mono (treiber_close_inv_timeless w1 hwf1) ?_
        -- Step 5 (offset 20): and x5, x2, #0x7ffff
        let rb5 := rb4.writeReg64 (.gpr 5#5) (rb4.x2 &&& 0x7FFFF#64)
        refine step_pure_mode (m := .div) 5 rfl (by bv_omega)
          (mod4_add (mod4_add halign (by decide)) (by decide)) (eval_and_x5_cnt _ rb4) ?_
        -- Step 6 (offset 24): add x5, x5, #1
        let rb6 := rb5.writeReg64 (.gpr 5#5) (rb5.x5 + 1#64)
        refine step_pure_mode (m := .div) 6 rfl (by bv_omega)
          (mod4_add (mod4_add (mod4_add halign (by decide)) (by decide)) (by decide))
          (eval_add_x5_1 _ rb5) ?_
        -- Step 7 (offset 28): orr x4, x5, x4, lsl #16
        let rb7 := rb6.writeReg64 (.gpr 4#5) (rb6.x5 ||| (rb6.x4 <<< 16))
        refine step_pure_mode (m := .div) 7 rfl (by bv_omega)
          (by
            have h28 : popPc + 16#64 + 4#64 + 4#64 + 4#64 = popPc + 28#64 := by bv_omega
            rw [h28]; exact mod4_add halign (by decide))
          (eval_orr_x4_x5_x4_lsl16 _ rb6) ?_
        -- Step 8 (offset 32): mov x5, x2
        let rb8 := rb7.writeReg64 (.gpr 5#5) rb7.x2
        refine step_pure_mode (m := .div) 8 rfl (by bv_omega)
          (by
            have h32 : popPc + 16#64 + 4#64 + 4#64 + 4#64 + 4#64 = popPc + 32#64 := by bv_omega
            rw [h32]; exact mod4_add halign (by decide))
          (eval_mov_x5_x2 _ rb7) ?_
        have hrb8_x0 : rb8.x0 = headAddr := by
          simp [rb8, rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x0]
        have hrb8_x2 : rb8.x2 = oldPacked := by
          simp [rb8, rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2]
        have hrb8_x3 : rb8.x3 = oldPtr := by
          simp [rb8, rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x3]
        have hrb8_x5 : rb8.x5 = oldPacked := by
          simp [rb8, rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2]
        have hrb8_x4 : rb8.x4 = (BitVec.ofNat 64 oldCnt + 1#64) ||| (loadedNext <<< 16) := by
          have h : rb8.x4 = ((oldPacked &&& 0x7FFFF#64) + 1#64) ||| (loadedNext <<< 16) := by
            simp [rb8, rb7, rb6, rb5, rb4, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb3_x2]
          rw [h, lfPack_and_cnt_mask holdPtr (by omega)]
        -- Step 9 (offset 36): CASAL x2, x4, [x0] via treiberStack_pop_cas
        have hpc36 : popPc + 16#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = popPc + 36#64 := by bv_omega
        rw [hpc36, wpModeStop_div]
        have hcal8 : PreservesCalleeRegs rb rb8 :=
          ((((hcal3.trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
            (preservesCalleeRegs_writeReg64_caller (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        have hretry : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x0 = headAddr →
            iprop(IH ∗ codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                  regsOwnAt tid rb' ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                  treiberPermit γ 1 ∗ K) ⊢
              wpStop prog stop tid E popPc := by
          intro rb' hcal' hx0'
          have hpack_loop :
              iprop(codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                    regsOwnAt tid rb' ∗ exclMonAt tid none ∗ isTreiberStack N γ headAddr P ∗
                    treiberPermit γ 1 ∗ K) ⊢ LoopP := by
            refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) rb' ?_
            refine Iris.BI.exists_intro_trans (PROP := MtIPropFor Extra) none ?_
            have hp : PreservesCalleeRegs rb rb' ∧ rb'.x0 = headAddr := ⟨hcal', hx0'⟩
            refine Entails.trans Iris.BI.emp_sep.mpr ?_
            refine Entails.trans (Iris.BI.sep_mono (Iris.BI.pure_intro hp) .rfl) ?_
            exact entails_of_ac (by ac_rfl)
          exact Entails.trans (Iris.BI.sep_mono .rfl hpack_loop) Iris.BI.wand_elim_left
        refine Entails.trans (entails_of_ac (show _ =
            iprop((codeWords (Extra := Extra) popPc treiberPopWords ∗ erasedTrace ∗
                   regsOwnAt tid rb8 ∗ exclMonAt tid r0 ∗ isTreiberStack N γ headAddr P ∗
                   (£ 1 : MtIPropFor Extra) ∗ treiberPermit γ 1 ∗
                   treiberHistObs γ oldCnt oldPtr oldNext ∗ Obs ∗ K ∗ IH) ∗
                  (treiberPoolMem γ oldPtr ∗ treiberCntLb γ oldCnt)) by ac_rfl)) ?_
        exact Entails.trans Iris.BI.sep_elim_left
          (treiberStack_pop_cas halign hsub hcal8 hrb8_x0 hrb8_x2 hrb8_x3 hrb8_x4 hrb8_x5
            holdPtr holdCnt_lt hempty hvalid_old hretry)

end ProofLib.Arm64.Concurrent.Lib
