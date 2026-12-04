/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrQryOK`, `KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`ofCapAndNat`, `e2eOpGuardCap` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`ofCapAndNat` in exported statements)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `.spqrBraidRecv` leaf of the Deliver arm (`HaltedKindDlBraidKEOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only.
1. `dlBraidRecv_toQ_len`: the query wire length bound `86 + bLen x.1 + bLen x.2.2` (no `2 ^ 20` cap on
   `x.1`: the Deliver arm feeds the kem-fail tracker's `B 32` state, not a `spqrStateSplit` output).
2. `KEOK.spqrTabledD`: the tabled-op `KEOK` rule under `SpqrQryOK` (same proof as H-C's
   `KEOK.spqrTabled`, re-stated locally).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicSpqrKemOp Env Expr Ty atomicE2EOps atomicSig)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap e2eOpSer
  e2eOpSer_bits sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.tabledOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK bLen spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits sessDomSer sessDomTy sessDom_noTbl
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)

/-- `.spqrBraidRecv` query wire length bound (prefix `[false, true]`, tag `≤ 20`, `u64` `64`). -/
theorem dlBraidRecv_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length
      ≤ 86 + bLen ℓ Pt x.1 + bLen ℓ Pt x.2.2 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrBraidRecv)
    (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl x)
  have hb' : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length =
      ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
        (spqrAOp ℓ MP .spqrBraidRecv) (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl).2.bits
        x).length := hb.symm
  rw [hb']
  have htag := sessOpTagBits_len_le (.spqr .spqrBraidRecv) rfl
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidRecv)).bitCodec
      (sessDom_noTbl (.spqr .spqrBraidRecv))).encode x).length =
      bLen ℓ Pt x.1 + ((BitCodec.encode x.2.1).length + bLen ℓ Pt x.2.2) := by
    change (aEnc ℓ Pt (.bytes 32) x.1 ++
      (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length = _
    simp only [bLen, List.length_append]
  have h64 := encode_bv_length x.2.1
  change ([false, true] ++ sessOpTagBits (.spqr .spqrBraidRecv) ++
    ((sessDomTy ℓ Pt (.spqr .spqrBraidRecv)).bitCodec
      (sessDom_noTbl (.spqr .spqrBraidRecv))).encode x).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil, hdom]
  omega

/-- Reusable `KEOK` rule for any tabled `AtomicSpqrKemOp`: since `e2eRawTbl` uses the identity
post-expression `.var .zero` on all SPQR/KEM ops, `Bpost = 0` and the raw guard-capped answer `y`
is returned directly at budget `Ba + Bq`. -/
theorem KEOK.spqrTabledD {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote →
        Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote →
        Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) := by
  have hnh : isNonHmacE2EOp (spqrAOp ℓ MP op) = true := by cases op <;> rfl
  refine KEOK.conseq
    (KEOK.tabledOp hWin hℓ hcap (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) hnh a
      (Ba := Ba) (Bq := Bq) (Bpost := 0) ha
      (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
      (fun ρ x y hP _ hx _ _ hsy => ⟨trivial, hQ ρ x y hP hx hsy, le_rfl⟩))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)


end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK
