/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase -- proof-setup: allow-public-import

/-!
# Symbolic Skeleton Instantiation Part 1 (`init`, `fin`, Base Arms, `send` Arms) (`PqCanonAuthIntExactXSkel`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXSkel

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmFinishC hmInitCK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (corruptFixedKB
  genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB registerFixedKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmSendKC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (FuelTag SymSkel baseWrap
  legSkelC onlineWrap primSkelC symBase1 symBase2 symBase3 symBase4 symBase12 symLegFin symLegInit
  symOnline5 symOnline6)

theorem skel_init (S : Setup) (q kOn kRo : Nat) :
    legSkelC (hmInitCK S q) = symLegInit.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_fin (S : Setup) (kOn kRo : Nat) :
    legSkelC (hmFinishC kOn) = symLegFin.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_b1 (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    primSkelC (baseWrap (fun fhst u =>
      initPrin1KeyFixedKB ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ fhst u)) =
      symBase1.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_b2 (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    primSkelC (baseWrap (fun fhst u =>
      corruptFixedKB ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ fhst u)) =
      symBase2.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_b3 (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    primSkelC (baseWrap (fun fhst x =>
      genSpkFixedKB ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ fhst x)) =
      symBase3.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_b4 (S : Setup) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    primSkelC (baseWrap (fun fhst x =>
      genOpkFixedKB ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ fhst x)) =
      symBase4.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_b12 (S : Setup) (kOn kRo : Nat) :
    primSkelC (baseWrap (fun fhst sk => registerFixedKB fhst sk)) =
      symBase12.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_on5 (S : Setup) (kOn kRo : Nat) :
    legSkelC (onlineWrap (arg := sendQTy) kOn
      (fun jt fhst mst x sh => hmSendKC S kOn kRo true jt fhst mst x sh)) =
      symOnline5.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

theorem skel_on6 (S : Setup) (kOn kRo : Nat) :
    legSkelC (onlineWrap (arg := sendQTy) kOn
      (fun jt fhst mst x sh => hmSendKC S kOn kRo false jt fhst mst x sh)) =
      symOnline6.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXSkel
