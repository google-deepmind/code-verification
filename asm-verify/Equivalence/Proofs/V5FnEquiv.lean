/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Basic
public import Equivalence.Proofs.FnEquivAdequacy
public import ProofLib.Arm64.ABI.V2.FnSpecAt

/-!
# ProofLib V2/V5 `FnSpecAt` → `FnEquiv` / `FnEquivSyms` Bridges (`Equivalence.Proofs.V5FnEquiv`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, zero TCB cost).
- **Purpose**: Connects first-class `AtomSep.ABI.V2.FnSpecAt` subroutine contracts (produced by
  ProofLib V5 `Arm64Bridge` Tier-0 `MidProg` / Tier-1 `Mem2Reg`+`BufReaches` exports and ProofLib
  V2 `v2_start`/`wp_ret` proofs, with zero dependency on deprecated Shallow V4) directly into
  `Equivalence.FnSide`, `Equivalence.FnSideFull`, `Equivalence.FnEquiv`, and
  `Equivalence.FnEquivSyms`.
- **Key Exports**:
  - `fnEquiv_of_sidesFull`
  - `fnSideFull_of_fnSpecAt`, `fnSideFull_of_fnSpecAt_fast`
  - `fnSide_of_fnSpecAt`, `fnSide_of_fnSpecAt_fast`
  - `fnEquivSymsFull_of_fnSpecAt_fast`, `fnEquivFull_of_fnSpecAt_fast`
  - `fnEquivSyms_of_fnSpecAt_fast`, `fnEquiv_of_fnSpecAt_fast`
-/

set_option autoImplicit false

namespace Equivalence

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2

/-- Same-symbol **`FnEquiv`** from two `FnSideFull` proofs sharing common `FnInputs`-indexed
    output buffer model `G`, GPR return model `R`, and SIMD/FP return model `FR`. -/
public theorem fnEquiv_of_sidesFull
    {elfA elfB : List (BitVec 8)} {sym : String} {io : FnIO} {stackA stackB : Nat}
    (G : FnInputs → Reg → Nat → List (BitVec 8))
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    (hA : FnSideFull elfA sym io stackA G R FR)
    (hB : FnSideFull elfB sym io stackB G R FR) :
    FnEquiv elfA elfB sym io stackA stackB :=
  fnEquivSyms_of_sidesFull G hA hB

/-- Lift a persistent `FnSpecAt` contract (from ProofLib V5 or V2) into `FnSideFull`. -/
public theorem fnSideFull_of_fnSpecAt
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : FnInputs → Reg → Nat → List (BitVec 8)}
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hnoSvc : RxNoSvc img)
    (hnoMsr : RxNoMsrTpidr img)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stk ∧
        (ctx ⊢ FnSpecAt (fun _ => False) entry spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnSideFull elfBytes sym io stk G R FR := by
  refine fnSideFull_of_abiCallOk hparse hsym hnoSvc hnoMsr hctx fun s0 he => ?_
  obtain ⟨spec, hflav, hstk, hfn, hns, hpre, hpost⟩ := hspec s0 he
  have habi : AtomSep.AbiCallOk (fun _ => False) entry ctx spec.toAbiSpec .sysv := by
    have h0 := abiCallOk_of_fnSpecAt hfn
    rwa [hflav] at h0
  exact ⟨spec.toAbiSpec, hstk, habi, hns, hpre, hpost⟩

/-- Fast-check wrapper around `fnSideFull_of_fnSpecAt`, discharging `RxNoSvc` and `RxNoMsrTpidr`
    via `fastCheckRxNoSvcNoMsrTpidr elfBytes = true`. -/
public theorem fnSideFull_of_fnSpecAt_fast
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : FnInputs → Reg → Nat → List (BitVec 8)}
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hfast : fastCheckRxNoSvcNoMsrTpidr elfBytes = true)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stk ∧
        (ctx ⊢ FnSpecAt (fun _ => False) entry spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnSideFull elfBytes sym io stk G R FR :=
  let hrx := rxNoSvcNoMsrTpidr_of_fastCheck hparse hfast
  fnSideFull_of_fnSpecAt hparse hsym hrx.1 hrx.2 hctx hspec

/-- Lift a persistent `FnSpecAt` contract into buffer-indexed `FnSide` (when `io.fRet = []`). -/
public theorem fnSide_of_fnSpecAt
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8)}
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hnoSvc : RxNoSvc img)
    (hnoMsr : RxNoMsrTpidr img)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stk ∧
        (ctx ⊢ FnSpecAt (fun _ => False) entry spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnSide elfBytes sym io stk G R := by
  refine fnSideFull_of_fnSpecAt hparse hsym hnoSvc hnoMsr hctx fun s0 he => ?_
  obtain ⟨spec, hflav, hstk, hfn, hns, hpre, hpost⟩ := hspec s0 he
  refine ⟨spec, hflav, hstk, hfn, hns, hpre, fun sf hp hpc hrun hcs hhold => ?_⟩
  obtain ⟨ho, hi, hv⟩ := hpost sf hp hpc hrun hcs hhold
  exact ⟨ho, hi, hv, fun v w hm => by simp [hfRet] at hm⟩

/-- Fast-check wrapper around `fnSide_of_fnSpecAt`, discharging `RxNoSvc` and `RxNoMsrTpidr`
    via `fastCheckRxNoSvcNoMsrTpidr elfBytes = true`. -/
public theorem fnSide_of_fnSpecAt_fast
    {elfBytes : List (BitVec 8)} {img : ElfImage} {sym : String} {entry : BitVec 64}
    {io : FnIO} {stk : Nat}
    {G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8)}
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctx : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsym : findSymbolAddr? img sym = some entry)
    (hfast : fastCheckRxNoSvcNoMsrTpidr elfBytes = true)
    (hctx : ∀ m, ElfCodeLoaded img m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom img) ⊢ |==> ctx)
    (hspec : ∀ s0 : State, FnEntry img entry io stk s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stk ∧
        (ctx ⊢ FnSpecAt (fun _ => False) entry spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep img ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnSide elfBytes sym io stk G R :=
  let hrx := rxNoSvcNoMsrTpidr_of_fastCheck hparse hfast
  fnSide_of_fnSpecAt hparse hsym hrx.1 hrx.2 hctx hspec hfRet

/-- One-call `FnEquivSyms` (full `FnInputs` including `inScalar`, `fArgs`, and `fRet`) directly
    from two persistent `FnSpecAt` proofs sharing pure functional models `G`, `R`, `FR`. -/
public theorem fnEquivSymsFull_of_fnSpecAt_fast
    {elfA elfB : List (BitVec 8)} {imgA imgB : ElfImage}
    {symA symB : String} {entryA entryB : BitVec 64}
    {io : FnIO} {stackA stackB : Nat}
    (G : FnInputs → Reg → Nat → List (BitVec 8))
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctxA ctxB : AtomSep.SepProp} [AtomSep.SepPersistent ctxA] [AtomSep.SepPersistent ctxB]
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hsymA : findSymbolAddr? imgA symA = some entryA)
    (hfastA : fastCheckRxNoSvcNoMsrTpidr elfA = true)
    (hctxA : ∀ m, ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hspecA : ∀ s0 : State, FnEntry imgA entryA io stackA s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackA ∧
        (ctxA ⊢ FnSpecAt (fun _ => False) entryA spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgA ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w)))
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hsymB : findSymbolAddr? imgB symB = some entryB)
    (hfastB : fastCheckRxNoSvcNoMsrTpidr elfB = true)
    (hctxB : ∀ m, ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hspecB : ∀ s0 : State, FnEntry imgB entryB io stackB s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackB ∧
        (ctxB ⊢ FnSpecAt (fun _ => False) entryB spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgB ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnEquivSyms elfA elfB symA symB io stackA stackB :=
  fnEquivSyms_of_sidesFull G
    (fnSideFull_of_fnSpecAt_fast hparseA hsymA hfastA hctxA hspecA)
    (fnSideFull_of_fnSpecAt_fast hparseB hsymB hfastB hctxB hspecB)

/-- One-call same-symbol `FnEquiv` (full `FnInputs`) directly from two persistent `FnSpecAt`
    proofs sharing pure functional models `G`, `R`, `FR`. -/
public theorem fnEquivFull_of_fnSpecAt_fast
    {elfA elfB : List (BitVec 8)} {imgA imgB : ElfImage}
    {sym : String} {entryA entryB : BitVec 64}
    {io : FnIO} {stackA stackB : Nat}
    (G : FnInputs → Reg → Nat → List (BitVec 8))
    {R : FnInputs → Reg → (w : Nat) → BitVec w}
    {FR : FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    {ctxA ctxB : AtomSep.SepProp} [AtomSep.SepPersistent ctxA] [AtomSep.SepPersistent ctxB]
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hsymA : findSymbolAddr? imgA sym = some entryA)
    (hfastA : fastCheckRxNoSvcNoMsrTpidr elfA = true)
    (hctxA : ∀ m, ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hspecA : ∀ s0 : State, FnEntry imgA entryA io stackA s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackA ∧
        (ctxA ⊢ FnSpecAt (fun _ => False) entryA spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgA ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w)))
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hsymB : findSymbolAddr? imgB sym = some entryB)
    (hfastB : fastCheckRxNoSvcNoMsrTpidr elfB = true)
    (hctxB : ∀ m, ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hspecB : ∀ s0 : State, FnEntry imgB entryB io stackB s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackB ∧
        (ctxB ⊢ FnSpecAt (fun _ => False) entryB spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgB ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (fnInputs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (fnInputs io s0) r w) ∧
          (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (fnInputs io s0) v w))) :
    FnEquiv elfA elfB sym io stackA stackB :=
  fnEquivSymsFull_of_fnSpecAt_fast G hparseA hsymA hfastA hctxA hspecA
    hparseB hsymB hfastB hctxB hspecB

/-- One-call dual-symbol `FnEquivSyms` (buffer-indexed `inBufs`, `io.fRet = []`) directly from
    two persistent `FnSpecAt` proofs sharing pure functional models `G` and `R`. -/
public theorem fnEquivSyms_of_fnSpecAt_fast
    {elfA elfB : List (BitVec 8)} {imgA imgB : ElfImage}
    {symA symB : String} {entryA entryB : BitVec 64}
    {io : FnIO} {stackA stackB : Nat}
    (G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8))
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctxA ctxB : AtomSep.SepProp} [AtomSep.SepPersistent ctxA] [AtomSep.SepPersistent ctxB]
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hsymA : findSymbolAddr? imgA symA = some entryA)
    (hfastA : fastCheckRxNoSvcNoMsrTpidr elfA = true)
    (hctxA : ∀ m, ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hspecA : ∀ s0 : State, FnEntry imgA entryA io stackA s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackA ∧
        (ctxA ⊢ FnSpecAt (fun _ => False) entryA spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgA ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hsymB : findSymbolAddr? imgB symB = some entryB)
    (hfastB : fastCheckRxNoSvcNoMsrTpidr elfB = true)
    (hctxB : ∀ m, ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hspecB : ∀ s0 : State, FnEntry imgB entryB io stackB s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackB ∧
        (ctxB ⊢ FnSpecAt (fun _ => False) entryB spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgB ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnEquivSyms elfA elfB symA symB io stackA stackB :=
  fnEquivSyms_of_sides G
    (fnSide_of_fnSpecAt_fast hparseA hsymA hfastA hctxA hspecA hfRet)
    (fnSide_of_fnSpecAt_fast hparseB hsymB hfastB hctxB hspecB hfRet)

/-- One-call same-symbol `FnEquiv` (buffer-indexed `inBufs`, `io.fRet = []`) directly from two
    persistent `FnSpecAt` proofs sharing pure functional models `G` and `R`. -/
public theorem fnEquiv_of_fnSpecAt_fast
    {elfA elfB : List (BitVec 8)} {imgA imgB : ElfImage}
    {sym : String} {entryA entryB : BitVec 64}
    {io : FnIO} {stackA stackB : Nat}
    (G : List (List (BitVec 8)) → Reg → Nat → List (BitVec 8))
    {R : List (List (BitVec 8)) → Reg → (w : Nat) → BitVec w}
    {ctxA ctxB : AtomSep.SepProp} [AtomSep.SepPersistent ctxA] [AtomSep.SepPersistent ctxB]
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hsymA : findSymbolAddr? imgA sym = some entryA)
    (hfastA : fastCheckRxNoSvcNoMsrTpidr elfA = true)
    (hctxA : ∀ m, ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hspecA : ∀ s0 : State, FnEntry imgA entryA io stackA s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackA ∧
        (ctxA ⊢ FnSpecAt (fun _ => False) entryA spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgA ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hsymB : findSymbolAddr? imgB sym = some entryB)
    (hfastB : fastCheckRxNoSvcNoMsrTpidr elfB = true)
    (hctxB : ∀ m, ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hspecB : ∀ s0 : State, FnEntry imgB entryB io stackB s0 →
      ∃ spec : CallSpec,
        spec.sig.flavor = .sysv ∧
        spec.sig.stackNeed ≤ stackB ∧
        (ctxB ⊢ FnSpecAt (fun _ => False) entryB spec) ∧
        (∀ rb', AtomSep.SepNoStop
          (spec.post (spec.sig.readArgs (MachineRegs.ofState s0)) (spec.sig.readRets rb'))) ∧
        (bufSep io s0 ∗ writableSep imgB ⊢ |==>
          spec.pre (spec.sig.readArgs (MachineRegs.ofState s0))) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          CalleeSavedPreserved s0 sf →
          AtomSep.GroundHoldsAt sf h_post
            (spec.post (spec.sig.readArgs (MachineRegs.ofState s0))
              (spec.sig.readRets (MachineRegs.ofState sf))) →
          (∀ r k, (r, k) ∈ io.args → k.isOut →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (inBufs io s0) r (k.size s0)) ∧
          (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
            sf.mem.readBytes (s0.readReg64 r) (k.size s0) =
              s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
          (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (inBufs io s0) r w)))
    (hfRet : io.fRet = [] := by rfl) :
    FnEquiv elfA elfB sym io stackA stackB :=
  fnEquivSyms_of_fnSpecAt_fast G hparseA hsymA hfastA hctxA hspecA
    hparseB hsymB hfastB hctxB hspecB hfRet

end Equivalence
