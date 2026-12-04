/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Honest Challenger Answers Satisfy `auHonAnsP` (`AuthGdhHonAns`)

Untrusted proof module (`std3` axioms only).

* `auHonAnsP_of_sigDdhHonest`: every `SigDdhAnsHonest` answer to a `pqAuthSigDdhWireSecW W` query,
  decoded via `ansBack`, satisfies the honest answer predicate `auHonAnsP`. The proof is a per-tag
  case split over the 21 `pqAuthSigAndDdhIface` tags, using the `CryptoWellFormedPrimitivesδ` /
  `SpqrOutBoundedLinear` byte-length lemmas from `ShortAnsWitness`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns

open OracleComp OracleSpec
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh (primSpec primImpl sigAndDdhSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen BLen.const BLen.eval_const
  BLen.eval_inc BLen.eval_add)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths pqAuthSigDdhWireSecW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigDdhAnsHonest)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadEnc_byte_len_le aeadDec_byte_len_le
  sigSign_byte_len hkdfDerive96_byte_lens rootCreateChain_byte_lens chainKdf_byte_lens
  deriveMsgKeys_byte_lens)

/-- **Honest challenger answers satisfy `auHonAnsP`** on every `pqAuthSigAndDdhIface` tag. -/
theorem auHonAnsP_of_sigDdhHonest (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW W).toQ g x))
    (h : SigDdhAnsHonest ((pqAuthSigDdhWireSecW W).toQ g x) a) :
    auHonAnsP g x ((pqAuthSigDdhWireSecW W).ansBack g x a) := by
  rcases g with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) |
      (_ | _ | _ | _ | _ | _ | _ | _)) | (_ | ⟨⟩)
  · -- x25519
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨sk, pk⟩ := x
    change a ∈ support (primImpl P (.x25519 sk pk)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (hP.x25519_len _ _)
  · -- x25519Base
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.x25519Base x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (hP.x25519Base_len _)
  · exact trivial
  · -- pow8
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.pow8 x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (hP.pow8_len _)
  · -- sigPkGen
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.sigPkGen x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]
    exact le_of_eq ((congrArg (fun f => List.length (f x)) hP.sigPkGen_eq_x25519Base).trans
      (hP.x25519Base_len x))
  · -- sigSign
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨sk, m, r⟩ := x
    change a ∈ support (primImpl P (.sigSign sk m r)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 64).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (sigSign_byte_len hP sk m r)
  · exact trivial
  · -- kemKeyGen
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.kemKeyGen x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    have hk := hP.kemKeyGen_valid x
    show List.length _ ≤ (BLen.const 1568).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 3168).eval 0 0 0 0
    rw [BLen.eval_const, BLen.eval_const]
    exact ⟨le_of_eq hk.1, le_of_eq hk.2⟩
  · -- kemEncaps
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨pk, r⟩ := x
    change a ∈ support (primImpl P (.kemEncaps pk r)) at ha
    simp only [primImpl, support_pure] at ha
    rcases a with _ | ⟨ss, ct⟩
    · exact trivial
    · have hk := hP.kemEncaps_len pk r ss ct ha.symm
      show List.length ss ≤ (BLen.const 32).eval 0 0 0 0 ∧
        List.length ct ≤ (BLen.const 1568).eval 0 0 0 0
      rw [BLen.eval_const, BLen.eval_const, hk.1, hk.2]
      exact ⟨le_rfl, le_rfl⟩
  · -- kemDecaps
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨sk, ct⟩ := x
    change a ∈ support (primImpl P (.kemDecaps sk ct)) at ha
    simp only [primImpl, support_pure] at ha
    rcases a with _ | ss
    · exact trivial
    · have hk := hP.kemDecaps_len sk ct ss ha.symm
      show List.length ss ≤ (BLen.const 32).eval 0 0 0 0
      rw [BLen.eval_const, hk]
  · -- hkdfDerive96
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.hkdfDerive96 x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    have hk := hkdfDerive96_byte_lens hP x
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 32).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    simp only [BLen.eval_const]
    exact ⟨hk.1.le, hk.2.1.le, hk.2.2.le⟩
  · -- rootCreateChain
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨rk, dh⟩ := x
    change a ∈ support (primImpl P (.rootCreateChain rk dh)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    have hk := rootCreateChain_byte_lens hP rk dh
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    simp only [BLen.eval_const]
    exact ⟨hk.1.le, hk.2.le⟩
  · -- chainKdfSeed
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.chainKdfSeed x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (chainKdf_byte_lens hP x).1
  · -- chainKdfNext
    obtain ⟨P, hP, -, ha⟩ := h
    change a ∈ support (primImpl P (.chainKdfNext x)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0
    rw [BLen.eval_const]; exact le_of_eq (chainKdf_byte_lens hP x).2
  · -- spqrInitSend
    obtain ⟨P, hP, hSp, ha⟩ := h
    obtain ⟨k, r⟩ := x
    change a ∈ support (primImpl P (.spqrInitSend k r)) at ha
    simp only [primImpl, support_pure] at ha
    rcases a with _ | ⟨stA, salt, pq⟩
    · exact trivial
    · obtain ⟨hA, hM⟩ := hSp.1 k r stA salt pq ha.symm
      refine ⟨?_, ?_, ?_⟩
      · show List.length stA ≤
          (((BLen.const k.length).add (BLen.const r.length)).inc 8128).eval 0 0 0 0
        simp only [BLen.eval_inc, BLen.eval_add, BLen.eval_const]; exact hA
      · rcases salt with _ | s
        · exact trivial
        · obtain ⟨stB, hRecv⟩ := hP.spqr_corr k r stA (some s) pq ha.symm
          have hsl := hP.spqrInitRecv_salt_len k pq stB s hRecv
          show List.length s ≤ (BLen.const 32).eval 0 0 0 0
          rw [BLen.eval_const]; omega
      · show List.length pq ≤
          (((BLen.const k.length).add (BLen.const r.length)).inc 8128).eval 0 0 0 0
        simp only [BLen.eval_inc, BLen.eval_add, BLen.eval_const]; exact hM
  · -- spqrInitRecv
    obtain ⟨P, hP, hSp, ha⟩ := h
    obtain ⟨k, m⟩ := x
    change a ∈ support (primImpl P (.spqrInitRecv k m)) at ha
    simp only [primImpl, support_pure] at ha
    rcases a with _ | ⟨stB, salt⟩
    · exact trivial
    · have hB := hSp.2 k m stB salt ha.symm
      refine ⟨?_, ?_⟩
      · show List.length stB ≤
          (((BLen.const k.length).add (BLen.const m.length)).inc 8160).eval 0 0 0 0
        simp only [BLen.eval_inc, BLen.eval_add, BLen.eval_const]; exact hB
      · rcases salt with _ | s
        · exact trivial
        · have hsl := hP.spqrInitRecv_salt_len k m stB s ha.symm
          show List.length s ≤ (BLen.const 32).eval 0 0 0 0
          rw [BLen.eval_const]; omega
  · -- deriveMsgKeys
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨k, s⟩ := x
    change a ∈ support (primImpl P (.deriveMsgKeys k s)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    have hd := deriveMsgKeys_byte_lens hP k s
    show List.length _ ≤ (BLen.const 32).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 32).eval 0 0 0 0 ∧
      List.length _ ≤ (BLen.const 16).eval 0 0 0 0
    simp only [BLen.eval_const]
    exact ⟨hd.1.le, hd.2.1.le, hd.2.2⟩
  · -- aeadEnc
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨mk, ad, pt⟩ := x
    change a ∈ support (primImpl P (.aeadEnc _ ad pt)) at ha
    simp only [primImpl, support_pure] at ha; subst ha
    show List.length _ ≤ ((BLen.const (List.length pt)).inc 24).eval 0 0 0 0
    rw [BLen.eval_inc, BLen.eval_const]
    exact aeadEnc_byte_len_le hP _ ad pt
  · -- aeadDec
    obtain ⟨P, hP, -, ha⟩ := h
    obtain ⟨mk, ad, ct⟩ := x
    change a ∈ support (primImpl P (.aeadDec _ ad ct)) at ha
    simp only [primImpl, support_pure] at ha
    rcases a with _ | pt
    · exact trivial
    · show List.length pt ≤ (BLen.const (List.length ct)).eval 0 0 0 0
      rw [BLen.eval_const]
      exact aeadDec_byte_len_le hP _ ad ct pt ha.symm
  · -- sign
    have h' : List.length a = 64 := h
    show List.length a ≤ (BLen.const 64).eval 0 0 0 0
    rw [BLen.eval_const]; exact h'.le
  · exact trivial

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
