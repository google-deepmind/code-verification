/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.WitnessParse

/-!
# Concrete 200-Node Certified DAG Data for `KeepOpkCli` (`DagData.lean`)

Stores the concrete 200-node DAG (`dagOp`, `dagBytes`) in depth-8 `BinTree`s and proves
`dag_nodes_ok`, `dag_no_collision`, `dag_no_ai_0100`, and wire/MAC byte equalities
`wmac0_eq_p2_message` / `wmac1_eq_p5_message`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
  (DagOp dagNodeOk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse (p2 p5)

inductive BinTree (α : Type) where
  | leaf (val : α)
  | branch (l r : BinTree α)

def BinTree.get {α : Type} : BinTree α → Nat → α
  | .leaf v, _ => v
  | .branch l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

abbrev dagSize : Nat := 200

abbrev id_empty : Nat := 0
abbrev id_b0 : Nat := 1
abbrev id_b1 : Nat := 2
abbrev id_b2 : Nat := 3
abbrev id_b3 : Nat := 4
abbrev id_b5 : Nat := 5
abbrev id_discont : Nat := 6
abbrev id_zeroKey : Nat := 7
abbrev id_pqLabel : Nat := 8
abbrev id_wrLabel : Nat := 9
abbrev id_wmkLabel : Nat := 10
abbrev id_alice : Nat := 11
abbrev id_bob : Nat := 12
abbrev id_pqInfo1 : Nat := 13
abbrev id_pqInfo2 : Nat := 14
abbrev id_pqInfo3 : Nat := 15
abbrev id_wrInfo1 : Nat := 16
abbrev id_wrInfo2 : Nat := 17
abbrev id_wmkInfo1 : Nat := 18
abbrev id_wmkInfo2 : Nat := 19
abbrev id_wmkInfo3 : Nat := 20
abbrev id_ikA : Nat := 21
abbrev id_ikB : Nat := 22
abbrev id_spkB : Nat := 23
abbrev id_pqskB : Nat := 24
abbrev id_opkB : Nat := 25
abbrev id_ikAPk : Nat := 26
abbrev id_ikBPk : Nat := 27
abbrev id_spkBPk : Nat := 28
abbrev id_opkBPk : Nat := 29
abbrev id_ikASer : Nat := 30
abbrev id_ikBSer : Nat := 31
abbrev id_pqpkB : Nat := 32
abbrev id_sec_ikA_0 : Nat := 33
abbrev id_sec_ikA_1 : Nat := 34
abbrev id_sec_ikA_2 : Nat := 35
abbrev id_sec_ikA_3 : Nat := 36
abbrev id_sec_ikA_4 : Nat := 37
abbrev id_sec_ikA_5 : Nat := 38
abbrev id_sec_ikA_6 : Nat := 39
abbrev id_sec_ikA_7 : Nat := 40
abbrev id_sec_ikA : Nat := 41
abbrev id_sec_ikB_0 : Nat := 42
abbrev id_sec_ikB_1 : Nat := 43
abbrev id_sec_ikB_2 : Nat := 44
abbrev id_sec_ikB_3 : Nat := 45
abbrev id_sec_ikB_4 : Nat := 46
abbrev id_sec_ikB_5 : Nat := 47
abbrev id_sec_ikB : Nat := 48
abbrev id_sec_spkB_0 : Nat := 49
abbrev id_sec_spkB_1 : Nat := 50
abbrev id_sec_spkB_2 : Nat := 51
abbrev id_sec_spkB_3 : Nat := 52
abbrev id_sec_spkB_4 : Nat := 53
abbrev id_sec_spkB_5 : Nat := 54
abbrev id_sec_spkB : Nat := 55
abbrev id_sec_pqskB_0 : Nat := 56
abbrev id_sec_pqskB_1 : Nat := 57
abbrev id_sec_pqskB_2 : Nat := 58
abbrev id_sec_pqskB_3 : Nat := 59
abbrev id_sec_pqskB_4 : Nat := 60
abbrev id_sec_pqskB_5 : Nat := 61
abbrev id_sec_pqskB : Nat := 62
abbrev id_sec_opkB_0 : Nat := 63
abbrev id_sec_opkB_1 : Nat := 64
abbrev id_sec_opkB_2 : Nat := 65
abbrev id_sec_opkB_3 : Nat := 66
abbrev id_sec_opkB_4 : Nat := 67
abbrev id_sec_opkB_5 : Nat := 68
abbrev id_sec_opkB : Nat := 69
abbrev id_s1_ek : Nat := 70
abbrev id_s1_e : Nat := 71
abbrev id_s1_dhsA : Nat := 72
abbrev id_s1_ekPk : Nat := 73
abbrev id_s1_dhsAPk : Nat := 74
abbrev id_s1_ct : Nat := 75
abbrev id_s1_ss : Nat := 76
abbrev id_dh_spkB_ikA : Nat := 77
abbrev id_s1_dh2 : Nat := 78
abbrev id_s1_dh3 : Nat := 79
abbrev id_s1_dh4 : Nat := 80
abbrev id_s1_ikm4 : Nat := 81
abbrev id_s1_ikm3 : Nat := 82
abbrev id_s1_ikm2 : Nat := 83
abbrev id_s1_ikm1 : Nat := 84
abbrev id_s1_ikm : Nat := 85
abbrev id_s1_prk : Nat := 86
abbrev id_s1_rk0 : Nat := 87
abbrev id_s1_c_rk0 : Nat := 88
abbrev id_s1_ck0 : Nat := 89
abbrev id_s1_c_ck0 : Nat := 90
abbrev id_s1_pqr : Nat := 91
abbrev id_s1_dh_rat : Nat := 92
abbrev id_s1_rat_prk : Nat := 93
abbrev id_s1_st_rk : Nat := 94
abbrev id_s1_c_st_rk : Nat := 95
abbrev id_s1_st_cks : Nat := 96
abbrev id_s1_st_sid : Nat := 97
abbrev id_coins0_32 : Nat := 98
abbrev id_coins0_64 : Nat := 99
abbrev id_nck0 : Nat := 100
abbrev id_seed0 : Nat := 101
abbrev id_salt0 : Nat := 102
abbrev id_pqm0 : Nat := 103
abbrev id_m0k_prk : Nat := 104
abbrev id_m0k_ck : Nat := 105
abbrev id_m0k_c2 : Nat := 106
abbrev id_m0k_mk : Nat := 107
abbrev id_m0k_c3 : Nat := 108
abbrev id_m0k_iv : Nat := 109
abbrev id_ct0 : Nat := 110
abbrev id_wire0 : Nat := 111
abbrev id_m0m_cm1 : Nat := 112
abbrev id_m0m_cm2 : Nat := 113
abbrev id_m0m_hm : Nat := 114
abbrev id_m0m_mac : Nat := 115
abbrev id_wmac0 : Nat := 116
abbrev id_dhsB1 : Nat := 117
abbrev id_dhsB1Pk : Nat := 118
abbrev id_dh_b1 : Nat := 119
abbrev id_b1_prk : Nat := 120
abbrev id_b1_rk : Nat := 121
abbrev id_c_b1_rk : Nat := 122
abbrev id_b1_cks : Nat := 123
abbrev id_s2_ek : Nat := 124
abbrev id_s2_e : Nat := 125
abbrev id_s2_dhsA : Nat := 126
abbrev id_s2_ekPk : Nat := 127
abbrev id_s2_dhsAPk : Nat := 128
abbrev id_s2_ct : Nat := 129
abbrev id_s2_ss : Nat := 130
abbrev id_s2_dh2 : Nat := 131
abbrev id_s2_dh3 : Nat := 132
abbrev id_s2_dh4 : Nat := 133
abbrev id_s2_ikm4 : Nat := 134
abbrev id_s2_ikm3 : Nat := 135
abbrev id_s2_ikm2 : Nat := 136
abbrev id_s2_ikm1 : Nat := 137
abbrev id_s2_ikm : Nat := 138
abbrev id_s2_prk : Nat := 139
abbrev id_s2_rk0 : Nat := 140
abbrev id_s2_c_rk0 : Nat := 141
abbrev id_s2_ck0 : Nat := 142
abbrev id_s2_c_ck0 : Nat := 143
abbrev id_s2_pqr : Nat := 144
abbrev id_s2_dh_rat : Nat := 145
abbrev id_s2_rat_prk : Nat := 146
abbrev id_s2_st_rk : Nat := 147
abbrev id_s2_c_st_rk : Nat := 148
abbrev id_s2_st_cks : Nat := 149
abbrev id_s2_st_sid : Nat := 150
abbrev id_coins1_32 : Nat := 151
abbrev id_coins1_64 : Nat := 152
abbrev id_nck1 : Nat := 153
abbrev id_seed1 : Nat := 154
abbrev id_salt1 : Nat := 155
abbrev id_pqm1 : Nat := 156
abbrev id_m1k_prk : Nat := 157
abbrev id_m1k_ck : Nat := 158
abbrev id_m1k_c2 : Nat := 159
abbrev id_m1k_mk : Nat := 160
abbrev id_m1k_c3 : Nat := 161
abbrev id_m1k_iv : Nat := 162
abbrev id_ct1 : Nat := 163
abbrev id_wire1 : Nat := 164
abbrev id_m1m_cm1 : Nat := 165
abbrev id_m1m_cm2 : Nat := 166
abbrev id_m1m_hm : Nat := 167
abbrev id_m1m_mac : Nat := 168
abbrev id_wmac1 : Nat := 169
abbrev id_tr2_z_k_prk : Nat := 170
abbrev id_tr2_z_k_ck : Nat := 171
abbrev id_tr2_z_k_c2 : Nat := 172
abbrev id_tr2_z_k_mk : Nat := 173
abbrev id_tr2_z_k_c3 : Nat := 174
abbrev id_tr2_z_k_iv : Nat := 175
abbrev id_tr2_z_m_cm1 : Nat := 176
abbrev id_tr2_z_m_cm2 : Nat := 177
abbrev id_tr2_z_m_hm : Nat := 178
abbrev id_tr2_z_m_mac : Nat := 179
abbrev id_tr5_z_k_prk : Nat := 180
abbrev id_tr5_z_k_ck : Nat := 181
abbrev id_tr5_z_k_c2 : Nat := 182
abbrev id_tr5_z_k_mk : Nat := 183
abbrev id_tr5_z_k_c3 : Nat := 184
abbrev id_tr5_z_k_iv : Nat := 185
abbrev id_tr5_z_m_cm1 : Nat := 186
abbrev id_tr5_z_m_cm2 : Nat := 187
abbrev id_tr5_z_m_hm : Nat := 188
abbrev id_tr5_z_m_mac : Nat := 189
abbrev id_tr5_s0_k_prk : Nat := 190
abbrev id_tr5_s0_k_ck : Nat := 191
abbrev id_tr5_s0_k_c2 : Nat := 192
abbrev id_tr5_s0_k_mk : Nat := 193
abbrev id_tr5_s0_k_c3 : Nat := 194
abbrev id_tr5_s0_k_iv : Nat := 195
abbrev id_tr5_s0_m_cm1 : Nat := 196
abbrev id_tr5_s0_m_cm2 : Nat := 197
abbrev id_tr5_s0_m_hm : Nat := 198
abbrev id_tr5_s0_m_mac : Nat := 199

private meta def buildBinTreeExpr (ty defE : Lean.Expr) (items : Array Lean.Expr) :
    Nat → Nat → Nat → Lean.Expr
  | 0, idx, _ => Lean.mkApp2 (Lean.mkConst ``BinTree.leaf) ty (items.getD idx defE)
  | d + 1, idx, step =>
    Lean.mkApp3 (Lean.mkConst ``BinTree.branch) ty
      (buildBinTreeExpr ty defE items d idx (step * 2))
      (buildBinTreeExpr ty defE items d (idx + step) (step * 2))

private meta def hexNibble (c : UInt8) : Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then v - 48
  else if 97 ≤ v && v ≤ 102 then v - 87
  else v - 55

private meta def mkHwBytesOfHex (arr : ByteArray) (lo hi : Nat) : Lean.Expr := Id.run do
  let bv8Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [0]) bv8Ty
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [0]) bv8Ty
  let n := (hi - lo) / 2
  let mut acc := nilE
  for k in [0:n] do
    let p := lo + 2 * (n - 1 - k)
    let b := hexNibble (arr.get! p) * 16 + hexNibble (arr.get! (p + 1))
    acc := Lean.mkApp2 consC (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 8) (Lean.mkNatLit b)) acc
  return acc

local elab "bin_tree% " d:num defT:term " ; " "[" elems:term,* "]" : term => do
  let defE ← Lean.Elab.Term.elabTerm defT none
  let ty ← Lean.Meta.inferType defE
  let mut items : Array Lean.Expr := #[]
  for e in elems.getElems do
    items := items.push (← Lean.Elab.Term.elabTerm e (some ty))
  return buildBinTreeExpr ty defE items d.getNat 0 1

local elab "hex_bin_tree% " d:num "[" chunks:str,* "]" : term => do
  let bv8Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)
  let hwTy := Lean.mkApp (Lean.mkConst ``List [0]) bv8Ty
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [0]) bv8Ty
  let mut full := ""
  for c in chunks.getElems do
    full := full ++ c.getString
  let arr := full.toByteArray
  let semi := ';'.toNat.toUInt8
  let mut items : Array Lean.Expr := #[]
  let mut i := 0
  while i < arr.size do
    let mut j := i
    while j < arr.size && arr.get! j != semi do
      j := j + 1
    items := items.push (mkHwBytesOfHex arr i j)
    i := j + 1
  return buildBinTreeExpr hwTy nilE items d.getNat 0 1

def dagOpTree : BinTree DagOp :=
  bin_tree% 8 (.lit []) ; [
  .lit [], .lit [0x00#8], .lit [0x01#8], .lit [0x02#8], .lit [0x03#8],
  .lit [0x05#8], .lit [0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8], .lit [0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8], .lit [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x54#8, 0x65#8, 0x78#8, 0x74#8, 0x5f#8, 0x58#8, 0x32#8, 0x35#8, 0x35#8, 0x31#8, 0x39#8, 0x5f#8, 0x53#8, 0x48#8, 0x41#8, 0x2d#8, 0x32#8, 0x35#8, 0x36#8, 0x5f#8, 0x43#8, 0x52#8, 0x59#8, 0x53#8, 0x54#8, 0x41#8, 0x4c#8, 0x53#8, 0x2d#8, 0x4b#8, 0x59#8, 0x42#8, 0x45#8, 0x52#8, 0x2d#8, 0x31#8, 0x30#8, 0x32#8, 0x34#8], .lit [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x52#8, 0x61#8, 0x74#8, 0x63#8, 0x68#8, 0x65#8, 0x74#8],
  .lit [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8], .lit [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8], .lit [0x62#8, 0x6f#8, 0x62#8], .concat 8 2, .concat 8 3,
  .concat 8 4, .concat 9 2, .concat 9 3, .concat 10 2, .concat 10 3,
  .concat 10 4, .rand 0 32, .rand 5 32, .rand 10 32, .rand 16 64,
  .rand 22 32, .dhPk 21, .dhPk 22, .dhPk 23, .dhPk 25,
  .concat 5 26, .concat 5 27, .lit [0xa8#8, 0x73#8, 0x0e#8, 0x93#8, 0x64#8, 0x58#8, 0x01#8, 0x0c#8, 0xbc#8, 0x88#8, 0xc9#8, 0x60#8, 0xd7#8, 0xa8#8, 0x81#8, 0xb9#8, 0x50#8, 0xbc#8, 0x17#8, 0xa6#8, 0x72#8, 0xb3#8, 0xfa#8, 0xc3#8, 0x2a#8, 0x10#8, 0x1b#8, 0x1f#8, 0x71#8, 0x99#8, 0x93#8, 0x37#8, 0xb6#8, 0xe9#8, 0xe6#8, 0xa5#8, 0xe9#8, 0xe0#8, 0xcd#8, 0x84#8, 0xf1#8, 0x7c#8, 0x3b#8, 0xf2#8, 0x67#8, 0x62#8, 0xc4#8, 0x9d#8, 0x96#8, 0x38#8, 0x82#8, 0x9d#8, 0xe6#8, 0xa1#8, 0xa1#8, 0xf7#8, 0x74#8, 0x53#8, 0x74#8, 0x42#8, 0x34#8, 0xa8#8, 0xb4#8, 0xaf#8, 0x72#8, 0x6b#8, 0x64#8, 0x90#8, 0x07#8, 0xd4#8, 0x2a#8, 0x68#8, 0xed#8, 0xc9#8, 0x76#8, 0x34#8, 0x5c#8, 0x23#8, 0xa4#8, 0x59#8, 0xc2#8, 0x32#8, 0x64#8, 0xaa#8, 0x15#8, 0x97#8, 0x91#8, 0x03#8, 0x83#8, 0x45#8, 0xa7#8, 0xc2#8, 0x7a#8, 0x5c#8, 0x50#8, 0x9f#8, 0xa9#8, 0xfb#8, 0x3b#8, 0xa1#8, 0x71#8, 0xb3#8, 0x4e#8, 0x6a#8, 0x78#8, 0x15#8, 0xf9#8, 0x3b#8, 0xa5#8, 0xf6#8, 0x7d#8, 0xfe#8, 0xca#8, 0x5a#8, 0xd7#8, 0xdc#8, 0x4d#8, 0x17#8, 0x6c#8, 0x43#8, 0x2d#8, 0x07#8, 0x78#8, 0x6f#8, 0x11#8, 0x6e#8, 0x20#8, 0x31#8, 0x74#8, 0xfb#8, 0x78#8, 0x20#8, 0x52#8, 0x93#8, 0x14#8, 0xbc#8, 0xc0#8, 0xa6#8, 0x8d#8, 0x11#8, 0xa2#8, 0x5e#8, 0x7a#8, 0x5d#8, 0x9a#8, 0xdc#8, 0xa5#8, 0x60#8, 0x89#8, 0x66#8, 0xb6#8, 0x4c#8, 0xb8#8, 0xac#8, 0x36#8, 0x72#8, 0xef#8, 0x6a#8, 0x85#8, 0xe7#8, 0x94#8, 0x21#8, 0xcb#8, 0x25#8, 0x17#8, 0x5a#8, 0x47#8, 0x27#8, 0xfe#8, 0x18#8, 0x55#8, 0x98#8, 0x67#8, 0x7c#8, 0x5d#8, 0x66#8, 0x66#8, 0xd6#8, 0x02#8, 0x1e#8, 0x1f#8, 0x17#8, 0x11#8, 0x47#8, 0xf0#8, 0xb5#8, 0x43#8, 0xd7#8, 0xb4#8, 0xae#8, 0x22#8, 0x46#8, 0x74#8, 0xe7#8, 0x37#8, 0x7d#8, 0x59#8, 0x14#8, 0xe6#8, 0x65#8, 0x64#8, 0x47#8, 0x43#8, 0xa1#8, 0x78#8, 0xfc#8, 0x6e#8, 0x5c#8, 0xea#8, 0x0d#8, 0x71#8, 0x5c#8, 0xbb#8, 0x5c#8, 0x21#8, 0x9d#8, 0x87#8, 0xc1#8, 0x70#8, 0x16#8, 0xe0#8, 0x3d#8, 0x8c#8, 0x76#8, 0xa8#8, 0xed#8, 0xc0#8, 0x84#8, 0xed#8, 0xb2#8, 0x8d#8, 0x74#8, 0x8a#8, 0x6d#8, 0xd9#8, 0x7b#8, 0x11#8, 0xe5#8, 0x96#8, 0xbf#8, 0x67#8, 0x93#8, 0x7c#8, 0xa8#8, 0x28#8, 0x9f#8, 0x9b#8, 0x7c#8, 0x1a#8, 0xb3#8, 0xc7#8, 0x09#8, 0xac#8, 0x25#8, 0xca#8, 0x09#8, 0xac#8, 0x33#8, 0x28#8, 0x9b#8, 0x4f#8, 0x86#8, 0x24#8, 0x12#8, 0x06#8, 0xb2#8, 0x2b#8, 0xdc#8, 0xd8#8, 0x2e#8, 0x35#8, 0xf0#8, 0x23#8, 0x52#8, 0x78#8, 0x40#8, 0x9e#8, 0x81#8, 0x74#8, 0x8d#8, 0x19#8, 0x35#8, 0x8c#8, 0xf5#8, 0x2b#8, 0x4b#8, 0xe4#8, 0x56#8, 0x5f#8, 0x84#8, 0xb4#8, 0xdc#8, 0x36#8, 0x87#8, 0x71#8, 0xe4#8, 0xb1#8, 0x22#8, 0x59#8, 0xbc#8, 0x0a#8, 0x3b#8, 0x11#8, 0x27#8, 0x0b#8, 0x26#8, 0xf1#8, 0x02#8, 0x7d#8, 0x32#8, 0xf5#8, 0x58#8, 0x73#8, 0x16#8, 0xa4#8, 0xc2#8, 0x55#8, 0x5e#8, 0x0f#8, 0x45#8, 0x37#8, 0xaf#8, 0x08#8, 0x15#8, 0xa6#8, 0xfc#8, 0x6c#8, 0x58#8, 0xe5#8, 0x90#8, 0xd2#8, 0xa4#8, 0x20#8, 0x6d#8, 0x5c#8, 0x29#8, 0x72#8, 0x21#8, 0x07#8, 0x6c#8, 0x57#8, 0xb8#8, 0xd8#8, 0x31#8, 0x2f#8, 0xec#8, 0x25#8, 0xc0#8, 0xf0#8, 0x91#8, 0x79#8, 0x8c#8, 0x61#8, 0xb5#8, 0x04#8, 0x09#8, 0x62#8, 0xd0#8, 0x61#8, 0x00#8, 0xc3#8, 0x16#8, 0x87#8, 0xa5#8, 0x0a#8, 0xa3#8, 0xac#8, 0x81#8, 0xb9#8, 0x9b#8, 0xf0#8, 0x49#8, 0xe7#8, 0x7a#8, 0x22#8, 0x7e#8, 0x5c#8, 0x1e#8, 0xb2#8, 0x52#8, 0x3a#8, 0x6a#8, 0x11#8, 0xb3#8, 0x4d#8, 0x86#8, 0xc7#8, 0x62#8, 0x49#8, 0x97#8, 0x6e#8, 0x41#8, 0x48#8, 0x71#8, 0x85#8, 0x84#8, 0x1b#8, 0xe4#8, 0x14#8, 0x24#8, 0x3b#8, 0x7e#8, 0x52#8, 0xc8#8, 0x4f#8, 0xbe#8, 0x66#8, 0x75#8, 0x83#8, 0x07#8, 0x3b#8, 0x2d#8, 0x58#8, 0x52#8, 0xcf#8, 0xe9#8, 0x74#8, 0x7a#8, 0xe7#8, 0x05#8, 0xad#8, 0x23#8, 0x94#8, 0xef#8, 0x52#8, 0x09#8, 0x46#8, 0xab#8, 0x53#8, 0x8a#8, 0xb6#8, 0xa0#8, 0x9c#8, 0x53#8, 0x59#8, 0x61#8, 0x74#8, 0x9e#8, 0x96#8, 0x12#8, 0x6e#8, 0x98#8, 0x30#8, 0x74#8, 0x1e#8, 0x64#8, 0x81#8, 0xa2#8, 0x28#8, 0x08#8, 0xb8#8, 0x89#8, 0xb7#8, 0x72#8, 0x67#8, 0x85#8, 0x3e#8, 0xc5#8, 0x6a#8, 0x02#8, 0xda#8, 0x16#8, 0x98#8, 0x7c#8, 0x1b#8, 0x61#8, 0xc8#8, 0x50#8, 0xd5#8, 0xdb#8, 0xc8#8, 0x4e#8, 0xe3#8, 0x11#8, 0x31#8, 0xb3#8, 0x32#8, 0x05#8, 0x55#8, 0x49#8, 0x56#8, 0x60#8, 0x33#8, 0x61#8, 0x9c#8, 0x7a#8, 0x8e#8, 0xec#8, 0x2c#8, 0xa2#8, 0xe1#8, 0x30#8, 0xc1#8, 0x98#8, 0x81#8, 0xb1#8, 0x30#8, 0xb4#8, 0x82#8, 0x42#8, 0x64#8, 0x3e#8, 0x5c#8, 0x62#8, 0xc5#8, 0xf3#8, 0x72#8, 0x88#8, 0xb4#8, 0x01#8, 0xe5#8, 0x37#8, 0xb6#8, 0x48#8, 0xa4#8, 0x45#8, 0x70#8, 0x21#8, 0x35#8, 0xd2#8, 0x81#8, 0x43#8, 0xf1#8, 0x09#8, 0xba#8, 0x0c#8, 0x6a#8, 0xcd#8, 0xbe#8, 0x19#8, 0x3b#8, 0x52#8, 0x86#8, 0x2b#8, 0x05#8, 0x46#8, 0x33#8, 0xc0#8, 0x60#8, 0xce#8, 0x18#8, 0x90#8, 0x57#8, 0x83#8, 0xd7#8, 0x32#8, 0xbc#8, 0xe0#8, 0x7b#8, 0x70#8, 0x68#8, 0x74#8, 0x6c#8, 0xf0#8, 0x33#8, 0xe3#8, 0x94#8, 0xab#8, 0x00#8, 0x01#8, 0x52#8, 0x88#8, 0x76#8, 0x38#8, 0xe3#8, 0xf1#8, 0x34#8, 0x65#8, 0x34#8, 0x1f#8, 0xe9#8, 0xc3#8, 0x29#8, 0x7e#8, 0x5c#8, 0x2c#8, 0xdc#8, 0xa7#8, 0xb6#8, 0x3b#8, 0x26#8, 0x52#8, 0x6b#8, 0x25#8, 0x05#8, 0x80#8, 0xb6#8, 0x74#8, 0x51#8, 0x55#8, 0x0c#8, 0xa0#8, 0x55#8, 0x31#8, 0xbc#8, 0xb5#8, 0xad#8, 0x27#8, 0x03#8, 0x26#8, 0x5e#8, 0x64#8, 0x4a#8, 0xf5#8, 0xe5#8, 0xca#8, 0x67#8, 0xb3#8, 0x74#8, 0x77#8, 0x8b#8, 0x7d#8, 0x91#8, 0x3b#8, 0xb3#8, 0x37#8, 0x16#8, 0x5c#8, 0xe5#8, 0xc7#8, 0x8c#8, 0xb9#8, 0x1c#8, 0x5d#8, 0x8a#8, 0x7a#8, 0xcf#8, 0xf2#8, 0x57#8, 0x11#8, 0x8d#8, 0xa5#8, 0x8f#8, 0xa5#8, 0xa5#8, 0x26#8, 0x63#8, 0x12#8, 0xc6#8, 0x69#8, 0x7a#8, 0x25#8, 0xfe#8, 0xb2#8, 0xae#8, 0x42#8, 0x06#8, 0xc8#8, 0x41#8, 0x29#8, 0x9e#8, 0xb7#8, 0x4c#8, 0x53#8, 0xae#8, 0x60#8, 0x7c#8, 0x85#8, 0xf7#8, 0x21#8, 0x60#8, 0x2c#8, 0x98#8, 0x25#8, 0x21#8, 0x89#8, 0x61#8, 0x65#8, 0x4f#8, 0x47#8, 0x16#8, 0x00#8, 0x3a#8, 0xf2#8, 0x90#8, 0x5f#8, 0x69#8, 0xad#8, 0xd5#8, 0xca#8, 0x5e#8, 0xe8#8, 0xf4#8, 0x44#8, 0x77#8, 0x26#8, 0x42#8, 0x55#8, 0xe1#8, 0x4a#8, 0x83#8, 0x69#8, 0x3a#8, 0x28#8, 0x26#8, 0x16#8, 0x93#8, 0x0b#8, 0xac#8, 0x09#8, 0x40#8, 0x95#8, 0xca#8, 0x61#8, 0xc1#8, 0x0e#8, 0xc1#8, 0xa4#8, 0xc2#8, 0x43#8, 0xa4#8, 0xbe#8, 0xf6#8, 0x0d#8, 0x41#8, 0xd7#8, 0x96#8, 0xb9#8, 0x26#8, 0x59#8, 0xdd#8, 0x4b#8, 0x67#8, 0xa6#8, 0xb8#8, 0x78#8, 0x15#8, 0x94#8, 0x94#8, 0x62#8, 0x66#8, 0x4b#8, 0xc1#8, 0x86#8, 0x8f#8, 0xf0#8, 0x49#8, 0x41#8, 0xf6#8, 0xe1#8, 0xaa#8, 0x69#8, 0xe4#8, 0x40#8, 0x05#8, 0x17#8, 0x19#8, 0x71#8, 0xb2#8, 0xcd#8, 0x5f#8, 0x7a#8, 0x10#8, 0xa9#8, 0x69#8, 0xbb#8, 0xcc#8, 0x88#8, 0x8c#8, 0xa6#8, 0x79#8, 0x28#8, 0x92#8, 0xd7#8, 0x15#8, 0xad#8, 0x29#8, 0xa6#8, 0xbd#8, 0x21#8, 0x9e#8, 0x32#8, 0x28#8, 0x28#8, 0x7a#8, 0x28#8, 0xad#8, 0x87#8, 0x57#8, 0x26#8, 0xde#8, 0x89#8, 0x22#8, 0x58#8, 0x15#8, 0x79#8, 0x7e#8, 0x80#8, 0x97#8, 0xd6#8, 0x70#8, 0x70#8, 0xc1#8, 0x3a#8, 0xbf#8, 0xb3#8, 0x97#8, 0x98#8, 0x92#8, 0x59#8, 0x64#8, 0x48#8, 0x09#8, 0x5f#8, 0xc0#8, 0xbb#8, 0x77#8, 0x5d#8, 0x86#8, 0xa8#8, 0xa5#8, 0xbc#8, 0x16#8, 0x22#8, 0x92#8, 0x42#8, 0x4c#8, 0xb2#8, 0x6f#8, 0xec#8, 0x92#8, 0x92#8, 0x9b#8, 0xac#8, 0x02#8, 0xdb#8, 0x3b#8, 0xcb#8, 0xa5#8, 0xfc#8, 0x9f#8, 0xe5#8, 0x14#8, 0x2a#8, 0xf9#8, 0x96#8, 0x7a#8, 0xb2#8, 0x02#8, 0x70#8, 0x8f#8, 0x35#8, 0x6a#8, 0x35#8, 0x42#8, 0x49#8, 0x86#8, 0x92#8, 0xaf#8, 0x1b#8, 0x14#8, 0x61#8, 0xfc#8, 0xe4#8, 0x8f#8, 0x6f#8, 0xc4#8, 0x2a#8, 0x4c#8, 0x13#8, 0x16#8, 0x13#8, 0x19#8, 0x64#8, 0x2f#8, 0x63#8, 0x10#8, 0xb5#8, 0x80#8, 0x6a#8, 0xd8#8, 0x99#8, 0x28#8, 0xb3#8, 0x2a#8, 0x1b#8, 0xea#8, 0x50#8, 0x7c#8, 0x99#8, 0x51#8, 0xb4#8, 0x58#8, 0xbb#8, 0x60#8, 0x9a#8, 0x41#8, 0xa1#8, 0xa3#8, 0x5b#8, 0xc6#8, 0x3a#8, 0xc0#8, 0x1c#8, 0x56#8, 0x8c#8, 0x31#8, 0x88#8, 0xb6#8, 0x10#8, 0x41#8, 0x62#8, 0x50#8, 0x16#8, 0x84#8, 0x0f#8, 0x07#8, 0x78#8, 0x2e#8, 0x9b#8, 0xc9#8, 0x86#8, 0xc6#8, 0x15#8, 0x16#8, 0xa4#8, 0x03#8, 0x7c#8, 0xf7#8, 0x27#8, 0x3d#8, 0x5c#8, 0x9c#8, 0x6b#8, 0x1a#8, 0x0a#8, 0x66#8, 0x44#8, 0x43#8, 0xb7#8, 0xb2#8, 0x88#8, 0x35#8, 0x3c#8, 0x81#8, 0x79#8, 0x8b#8, 0x37#8, 0xce#8, 0xa2#8, 0x3c#8, 0x3a#8, 0xb5#8, 0x3b#8, 0x18#8, 0x93#8, 0x26#8, 0x4b#8, 0xc8#8, 0x3b#8, 0x72#8, 0x6d#8, 0x31#8, 0x50#8, 0x42#8, 0x0b#8, 0x0d#8, 0x86#8, 0xec#8, 0xbf#8, 0xfa#8, 0xf3#8, 0x0c#8, 0x48#8, 0xab#8, 0xb5#8, 0x8d#8, 0x46#8, 0x02#8, 0x0b#8, 0x2c#8, 0x63#8, 0xf9#8, 0x61#8, 0x45#8, 0x99#8, 0x25#8, 0xa5#8, 0x4d#8, 0x1b#8, 0x5a#8, 0xed#8, 0x59#8, 0x1e#8, 0x05#8, 0x80#8, 0xae#8, 0xd6#8, 0x2b#8, 0x28#8, 0x88#8, 0x06#8, 0xac#8, 0x5f#8, 0x66#8, 0x8c#8, 0x53#8, 0x51#8, 0x07#8, 0xde#8, 0x56#8, 0x9d#8, 0x88#8, 0x0c#8, 0xca#8, 0xff#8, 0x8b#8, 0x11#8, 0x50#8, 0xf8#8, 0x24#8, 0xdd#8, 0x68#8, 0xb8#8, 0xf8#8, 0xba#8, 0xb7#8, 0x8f#8, 0x99#8, 0x22#8, 0xd9#8, 0x46#8, 0x86#8, 0xa8#8, 0x93#8, 0xa2#8, 0x5b#8, 0x26#8, 0x52#8, 0x79#8, 0xf1#8, 0x6f#8, 0x32#8, 0x9a#8, 0x5a#8, 0x0e#8, 0x99#8, 0x60#8, 0xed#8, 0xc4#8, 0x15#8, 0x4a#8, 0x34#8, 0x55#8, 0xd1#8, 0x73#8, 0x47#8, 0x9d#8, 0xda#8, 0xca#8, 0x87#8, 0x92#8, 0x92#8, 0xb3#8, 0x8c#8, 0xb5#8, 0xfb#8, 0xb1#8, 0xbb#8, 0x31#8, 0x66#8, 0x62#8, 0xdb#8, 0xe3#8, 0x12#8, 0x17#8, 0x51#8, 0x86#8, 0x36#8, 0x17#8, 0x1e#8, 0xff#8, 0x50#8, 0x3f#8, 0x5a#8, 0x32#8, 0x58#8, 0x2f#8, 0xfc#8, 0xc1#8, 0xac#8, 0x02#8, 0x34#8, 0xac#8, 0xea#8, 0x7e#8, 0x38#8, 0x54#8, 0x42#8, 0x84#8, 0x40#8, 0x51#8, 0xa4#8, 0xd4#8, 0x4b#8, 0x8e#8, 0xa2#8, 0x57#8, 0x69#8, 0x76#8, 0x74#8, 0x3e#8, 0x30#8, 0x92#8, 0xb2#8, 0xe5#8, 0x0c#8, 0x10#8, 0x64#8, 0xa7#8, 0x41#8, 0x15#8, 0xaf#8, 0xe0#8, 0xdc#8, 0x31#8, 0x0f#8, 0xb3#8, 0x8d#8, 0x47#8, 0x87#8, 0x5f#8, 0x10#8, 0x43#8, 0x0e#8, 0x3d#8, 0x93#8, 0x86#8, 0xa8#8, 0xf6#8, 0xc3#8, 0x0f#8, 0x87#8, 0x25#8, 0x37#8, 0x62#8, 0xbf#8, 0xd1#8, 0x3b#8, 0x5b#8, 0x48#8, 0x69#8, 0x47#8, 0xa1#8, 0x2b#8, 0x3e#8, 0xb9#8, 0x96#8, 0xa3#8, 0x36#8, 0xe2#8, 0x59#8, 0xd9#8, 0x82#8, 0x27#8, 0x2c#8, 0xaa#8, 0xcd#8, 0x0b#8, 0x2c#8, 0x4a#8, 0x73#8, 0xe8#8, 0xa6#8, 0xeb#8, 0xc8#8, 0x06#8, 0x2a#8, 0x25#8, 0xcb#8, 0xa4#8, 0xd4#8, 0x77#8, 0xaa#8, 0xdb#8, 0xbd#8, 0xb1#8, 0x03#8, 0xaf#8, 0xc7#8, 0x66#8, 0xc9#8, 0xdf#8, 0x6a#8, 0x62#8, 0x51#8, 0x44#8, 0xa6#8, 0xf3#8, 0x78#8, 0x3f#8, 0xa8#8, 0xfb#8, 0x41#8, 0x91#8, 0xbc#8, 0x5e#8, 0xc1#8, 0x08#8, 0x3b#8, 0x8a#8, 0x73#8, 0x38#8, 0x8c#8, 0x86#8, 0xab#8, 0x13#8, 0xe9#8, 0x3e#8, 0xd4#8, 0x87#8, 0x12#8, 0xe6#8, 0xf1#8, 0x03#8, 0x73#8, 0x90#8, 0x42#8, 0x1c#8, 0x14#8, 0x20#8, 0xf1#8, 0x0a#8, 0x41#8, 0xf1#8, 0x20#8, 0x42#8, 0x46#8, 0x13#8, 0x59#8, 0x4e#8, 0xd6#8, 0x6b#8, 0x20#8, 0xb9#8, 0xc3#8, 0x33#8, 0x51#8, 0xc9#8, 0x86#8, 0x53#8, 0x8f#8, 0xa1#8, 0xd8#8, 0x8e#8, 0x2a#8, 0xac#8, 0x22#8, 0x86#8, 0x7c#8, 0x63#8, 0xcb#8, 0xe9#8, 0x3b#8, 0x6f#8, 0xb7#8, 0x90#8, 0xf3#8, 0xa8#8, 0xbc#8, 0x2c#8, 0xe3#8, 0x58#8, 0x60#8, 0xf6#8, 0x9f#8, 0x33#8, 0x6a#8, 0x79#8, 0x4e#8, 0x87#8, 0x80#8, 0xb9#8, 0xe6#8, 0x5d#8, 0x47#8, 0x92#8, 0x6c#8, 0xcb#8, 0x49#8, 0x13#8, 0x16#8, 0xd4#8, 0x14#8, 0xe8#8, 0xe2#8, 0x35#8, 0xb8#8, 0x8b#8, 0xcd#8, 0x2f#8, 0x07#8, 0x55#8, 0x39#8, 0x33#8, 0xc9#8, 0x02#8, 0x5a#8, 0x95#8, 0x72#8, 0x3c#8, 0x11#8, 0x5d#8, 0xfa#8, 0xad#8, 0x68#8, 0x29#8, 0x89#8, 0x51#8, 0x75#8, 0xa5#8, 0xd2#8, 0x65#8, 0x27#8, 0xb9#8, 0x58#8, 0x17#8, 0x03#8, 0xe2#8, 0xc4#8, 0x7c#8, 0x52#8, 0x82#8, 0xa0#8, 0xaa#8, 0x62#8, 0x70#8, 0x40#8, 0xc6#8, 0xf7#8, 0x90#8, 0x8d#8, 0xbf#8, 0x26#8, 0xcf#8, 0xc5#8, 0x62#8, 0x34#8, 0xf1#8, 0xf9#8, 0x36#8, 0x72#8, 0x39#8, 0x99#8, 0x4f#8, 0xab#8, 0x55#8, 0x5e#8, 0x92#8, 0x03#8, 0x8d#8, 0x6c#8, 0x50#8, 0x96#8, 0x6a#8, 0xbf#8, 0x0f#8, 0xc9#8, 0x24#8, 0xdf#8, 0x04#8, 0x8b#8, 0x02#8, 0x34#8, 0x9a#8, 0x4b#8, 0xc5#8, 0x9c#8, 0x08#8, 0x29#8, 0xb8#8, 0xd8#8, 0x2c#8, 0x42#8, 0xcf#8, 0xa1#8, 0x7b#8, 0xbf#8, 0x21#8, 0xcf#8, 0x82#8, 0xeb#8, 0x1b#8, 0xcb#8, 0x83#8, 0x1d#8, 0x86#8, 0x1a#8, 0x48#8, 0xdc#8, 0x39#8, 0x23#8, 0xed#8, 0x84#8, 0xcc#8, 0xe4#8, 0xa6#8, 0x15#8, 0xc2#8, 0x6b#8, 0x70#8, 0xb7#8, 0x89#8, 0xb9#8, 0x1d#8, 0xb0#8, 0x6a#8, 0x9c#8, 0xc7#8, 0x32#8, 0x4c#8, 0x8b#8, 0xaa#8, 0x0f#8, 0xd8#8, 0x6a#8, 0x52#8, 0xd4#8, 0xb2#8, 0x90#8, 0x3b#8, 0x01#8, 0x5d#8, 0x8b#8, 0xb4#8, 0xb6#8, 0x09#8, 0x85#8, 0x1c#8, 0x83#8, 0x82#8, 0x7f#8, 0x61#8, 0xca#8, 0xea#8, 0x67#8, 0x58#8, 0x9d#8, 0x12#8, 0x76#8, 0x87#8, 0x5b#8, 0x1a#8, 0xe8#8, 0x35#8, 0x7c#8, 0xe6#8, 0x42#8, 0xa5#8, 0x18#8, 0xa6#8, 0x0e#8, 0xed#8, 0x25#8, 0xa2#8, 0xfc#8, 0x38#8, 0xac#8, 0xa9#8, 0x0b#8, 0x6f#8, 0x13#8, 0x59#8, 0x87#8, 0x7b#8, 0x4a#8, 0x45#8, 0xb9#8, 0x2b#8, 0x72#8, 0x5e#8, 0x75#8, 0x87#8, 0x9b#8, 0xa2#8, 0xaf#8, 0xfc#8, 0x05#8, 0x09#8, 0xe4#8, 0x89#8, 0x6a#8, 0x4c#8, 0x5c#8, 0x7b#8, 0x28#8, 0xd6#8, 0x37#8, 0x91#8, 0x36#8, 0x59#8, 0x6c#8, 0x0a#8, 0x0c#8, 0x8e#8, 0x68#8, 0x52#8, 0xe0#8, 0xbc#8, 0x0a#8, 0xe8#8, 0xda#8, 0x3b#8, 0x39#8, 0x0a#8, 0x9d#8, 0x55#8, 0x35#8, 0xc4#8, 0xbf#8, 0xf1#8, 0xad#8, 0x30#8, 0x18#8, 0x49#8, 0x2d#8, 0x1a#8, 0xa7#8, 0x99#8, 0x06#8, 0x46#8, 0xe2#8, 0x2a#8, 0x7e#8, 0x79#8, 0x95#8, 0x37#8, 0xaa#8, 0x50#8, 0xc6#8, 0xbf#8, 0x42#8, 0x64#8, 0xbf#8, 0x61#8, 0x98#8, 0x9f#8, 0x89#8, 0x70#8, 0x00#8, 0x91#8, 0x32#8, 0x54#8, 0x1c#8, 0x7a#8, 0x43#8, 0xc1#8, 0x2b#8, 0x78#8, 0x70#8, 0xf8#8, 0x69#8, 0x6f#8, 0x78#8, 0x97#8, 0xbd#8, 0xbf#8, 0xd2#8, 0x1a#8, 0x75#8, 0x19#8, 0x26#8, 0x19#8, 0xa4#8, 0x44#8, 0x6a#8, 0x9f#8, 0x08#8], .concat 1 21, .concat 1 33,
  .concat 11 34, .concat 1 35, .concat 2 36, .concat 2 37, .concat 2 38,
  .concat 2 39, .concat 2 40, .concat 1 22, .concat 1 42, .concat 12 43,
  .concat 1 44, .concat 2 45, .concat 2 46, .concat 2 47, .concat 2 23,
  .concat 1 49, .concat 12 50, .concat 1 51, .concat 2 52, .concat 2 53,
  .concat 2 54, .concat 1 24, .concat 2 56, .concat 12 57, .concat 1 58,
  .concat 2 59, .concat 2 60, .concat 2 61, .concat 2 25, .concat 2 63,
  .concat 12 64, .concat 1 65, .concat 2 66, .concat 2 67, .concat 2 68,
  .rand 26 32, .rand 27 32, .rand 28 32, .dhPk 70, .dhPk 72,
  .kemEncap 32 71, .kemSS 32 71, .dh 28 21, .dh 27 70, .dh 28 70,
  .dh 29 70, .concat 80 76, .concat 79 81, .concat 78 82, .concat 77 83,
  .concat 6 84, .kdf 7 85, .kdf 86 13, .concat 87 14, .kdf 86 88,
  .concat 89 15, .kdf 86 90, .dh 28 72, .kdf 87 92, .kdf 93 16,
  .concat 94 17, .kdf 93 95, .concat 74 87, .rand 36 32, .rand 36 64,
  .kdf 96 3, .kdf 96 2, .lit [0x60#8, 0x4a#8, 0xf7#8, 0xc9#8, 0xe1#8, 0x80#8, 0xa1#8, 0xb4#8, 0x28#8, 0x1d#8, 0x77#8, 0x75#8, 0x04#8, 0x01#8, 0x95#8, 0x50#8, 0x61#8, 0xab#8, 0xf3#8, 0x72#8, 0x30#8, 0x1a#8, 0xec#8, 0xa2#8, 0xda#8, 0xb6#8, 0x9e#8, 0x02#8, 0x61#8, 0xcd#8, 0xb8#8, 0x95#8], .lit [0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8, 0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8, 0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8, 0x0b#8], .kdf 102 101,
  .kdf 104 18, .concat 105 19, .kdf 104 106, .concat 107 20, .kdf 104 108,
  .symEncPt 105 109 35 [0x6d#8, 0x31#8], .trWire 4 74 0 0 110 103 [0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8], .concat 31 111, .concat 30 112, .kdf 107 113,
  .trunc8 114, .concat 111 115, .rand 42 32, .dhPk 117, .dh 74 117,
  .kdf 94 119, .kdf 120 16, .concat 121 17, .kdf 120 122, .rand 52 32,
  .rand 53 32, .rand 54 32, .dhPk 124, .dhPk 126, .kemEncap 32 125,
  .kemSS 32 125, .dh 27 124, .dh 28 124, .dh 29 124, .concat 133 130,
  .concat 132 134, .concat 131 135, .concat 77 136, .concat 6 137, .kdf 7 138,
  .kdf 139 13, .concat 140 14, .kdf 139 141, .concat 142 15, .kdf 139 143,
  .dh 28 126, .kdf 140 145, .kdf 146 16, .concat 147 17, .kdf 146 148,
  .concat 128 140, .rand 62 32, .rand 62 64, .kdf 149 3, .kdf 149 2,
  .lit [0x87#8, 0xed#8, 0x3b#8, 0x5b#8, 0xfa#8, 0x04#8, 0x03#8, 0x27#8, 0x89#8, 0x99#8, 0x0b#8, 0x4e#8, 0xa9#8, 0x2c#8, 0x53#8, 0xed#8, 0x74#8, 0xb0#8, 0xfd#8, 0x71#8, 0xc2#8, 0x8b#8, 0xc2#8, 0xa4#8, 0xbc#8, 0x3d#8, 0xfb#8, 0xc0#8, 0xc1#8, 0x0a#8, 0x4d#8, 0xa1#8], .lit [0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0x86#8, 0x58#8, 0x5a#8, 0x4c#8, 0x2f#8, 0x55#8, 0xa4#8, 0xa2#8, 0xd5#8, 0x8a#8, 0xee#8, 0x56#8, 0xab#8, 0x52#8, 0xdc#8, 0x37#8, 0x85#8, 0x62#8, 0x8f#8, 0xa4#8, 0x48#8, 0xe6#8, 0x34#8, 0xe4#8, 0x78#8, 0xc8#8, 0xdc#8, 0x86#8, 0x6a#8, 0xdf#8, 0x8c#8, 0x96#8], .kdf 155 154, .kdf 157 18, .concat 158 19,
  .kdf 157 159, .concat 160 20, .kdf 157 161, .symEncPt 158 162 61 [0x6d#8, 0x32#8], .trWire 4 128 0 0 163 156 [0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8],
  .concat 31 164, .concat 30 165, .kdf 160 166, .trunc8 167, .concat 164 168,
  .kdf 7 101, .kdf 170 18, .concat 171 19, .kdf 170 172, .concat 173 20,
  .kdf 170 174, .concat 31 111, .concat 30 176, .kdf 173 177, .trunc8 178,
  .kdf 7 154, .kdf 180 18, .concat 181 19, .kdf 180 182, .concat 183 20,
  .kdf 180 184, .concat 31 164, .concat 30 186, .kdf 183 187, .trunc8 188,
  .kdf 102 154, .kdf 190 18, .concat 191 19, .kdf 190 192, .concat 193 20,
  .kdf 190 194, .concat 31 164, .concat 30 196, .kdf 193 197, .trunc8 198
  ]

def dagBytesTree : BinTree HwBytes :=
  hex_bin_tree% 8 [
  ";00;01;02;03;05;ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;0000000000000000000000000000000000000000000000000000000000000000;",
  "57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d31303234;5768697370657252617463686574;576869737065724d6573736167654b657973;616c696365;626f62;57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323401;57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323402;57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323403;",
  "576869737065725261746368657401;576869737065725261746368657402;576869737065724d6573736167654b65797301;576869737065724d6573736167654b65797302;576869737065724d6573736167654b65797303;185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;00dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;8020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;",
  "10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;5892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c;f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62;b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418;1a73a1742db3f47d84c5261d853bb7ac5a8760da9063c0eb5be0b23e4689ba6c;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c;05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62;",
  "a8730e936458010cbc88c960d7a881b950bc17a672b3fac32a101b1f71999337b6e9e6a5e9e0cd84f17c3bf26762c49d9638829de6a1a1f77453744234a8b4af726b649007d42a68edc976345c23a459c23264aa159791038345a7c27a5c509fa9fb3ba171b34e6a7815f93ba5f67dfeca5ad7dc4d176c432d07786f116e203174fb7820529314bcc0a68d11a25e7a5d9adca5608966b64cb8ac3672ef6a85e79421cb25175a4727fe185598677c5d6666d6021e1f171147f0b543d7b4ae224674e7377d5914e665644743a178fc6e5cea0d715cbb5c219d87c17016e03d8c76a8edc084edb28d748a6dd97b11e596bf67937ca8289f9b7c1ab3c709ac25ca09ac33289b4f86241206b22bdcd82e35f0235278409e81748d19358cf52b4be4565f84b4dc368771e4b12259bc0a3b11270b26f1027d32f5587316a4c2555e0f4537af0815a6fc6c58e590d2a4206d5c297221076c57b8d8312fec25c0f091798c61b5040962d06100c31687a50aa3ac81b99bf049e77a227e5c1eb2523a6a11b34d86c76249976e41487185841be414243b7e52c84fbe667583073b2d5852cfe9747ae705ad2394ef520946ab538ab6a09c535961749e96126e9830741e6481a22808b889b77267853ec56a02da16987c1b61c850d5dbc84ee31131b332055549566033619c7a8eec2ca2e130c19881b130b48242643e5c62c5f37288b401e537b648a445702135d28143f109ba0c6acdbe193b52862b054633c060ce18905783d732bce07b7068746cf033e394ab000152887638e3f13465341fe9c3297e5c2cdca7b63b26526b250580b67451550ca05531bcb5ad2703265e644af5e5ca67b374778b7d913bb337165ce5c78cb91c5d8a7acff257118da58fa5a5266312c6697a25feb2ae4206c841299eb74c53ae607c85f721602c9825218961654f4716003af2905f69add5ca5ee8f44477264255e14a83693a282616930bac094095ca61c10ec1a4c243a4bef60d41d796b92659dd4b67a6b87815949462664bc1868ff04941f6e1aa69e44005171971b2cd5f7a10a969bbcc888ca6792892d715ad29a6bd219e3228287a28ad875726de89225815797e8097d67070c13abfb3979892596448095fc0bb775d86a8a5bc162292424cb26fec92929bac02db3bcba5fc9fe5142af9967ab202708f356a3542498692af1b1461fce48f6fc42a4c13161319642f6310b5806ad89928b32a1bea507c9951b458bb609a41a1a35bc63ac01c568c3188b61041625016840f07782e9bc986c61516a4037cf7273d5c9c6b1a0a664443b7b288353c81798b37cea23c3ab53b1893264bc83b726d3150420b0d86ecbffaf30c48abb58d46020b2c63f961459925a54d1b5aed591e0580aed62b288806ac5f668c535107de569d880ccaff8b1150f824dd68b8f8bab78f9922d94686a893a25b265279f16f329a5a0e9960edc4154a3455d173479ddaca879292b38cb5fbb1bb316662dbe31217518636171eff503f5a32582ffcc1ac0234acea7e385442844051a4d44b8ea2576976743e3092b2e50c1064a74115afe0dc310fb38d47875f10430e3d9386a8f6c30f87253762bfd13b5b486947a12b3eb996a336e259d982272caacd0b2c4a73e8a6ebc8062a25cba4d477aadbbdb103afc766c9df6a625144a6f3783fa8fb4191bc5ec1083b8a73388c86ab13e93ed48712e6f1037390421c1420f10a41f120424613594ed66b20b9c33351c986538fa1d88e2aac22867c63cbe93b6fb790f3a8bc2ce35860f69f336a794e8780b9e65d47926ccb491316d414e8e235b88bcd2f07553933c9025a95723c115dfaad6829895175a5d26527b9581703e2c47c5282a0aa627040c6f7908dbf26cfc56234f1f9367239994fab555e92038d6c50966abf0fc924df048b02349a4bc59c0829b8d82c42cfa17bbf21cf82eb1bcb831d861a48dc3923ed84cce4a615c26b70b789b91db06a9cc7324c8baa0fd86a52d4b2903b015d8bb4b609851c83827f61caea67589d1276875b1ae8357ce642a518a60eed25a2fc38aca90b6f1359877b4a45b92b725e75879ba2affc0509e4896a4c5c7b28d6379136596c0a0c8e6852e0bc0ae8da3b390a9d5535c4bff1ad3018492d1aa7990646e22a7e799537aa50c6bf4264bf61989f8970009132541c7a43c12b7870f8696f7897bdbfd21a75192619a4446a9f08;00185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;0000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;00616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;0100616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;010100616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;01010100616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;",
  "0101010100616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;010101010100616c6963650000185321406256b1295905175e2aa18206f73b7e3cca5b12a80c75730d1d5b3865;0000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;626f62000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;00626f62000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;0100626f62000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;010100626f62000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;",
  "01010100626f62000000dff8f55026ac13acd4d541307b9350191de53372bb8ec2a86367ed82429c5e;018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;00018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;626f6200018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;00626f6200018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;0100626f6200018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;010100626f6200018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;01010100626f6200018020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563;",
  "0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;626f62010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;00626f62010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;0100626f62010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;010100626f62010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;01010100626f62010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000;015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;",
  "01015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;626f6201015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;00626f6201015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;0100626f6201015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;010100626f6201015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;01010100626f6201015892fee8e066c9519b5ed3f8e95ec2b3d13323a29b7a4e88797611af1bacd350;49c93ba96e848e114ccd7a9ac6fa2f998172a9bdebc69e1b8b4e2a527db2be9e;0505e612323b38a443fc3f84849df4bad5141e073f08fc1c068cd13fc0bcdb26;",
  "4a260419c077fbe8fa8e46b8368f6f20481ee60124cec354836099e2304f9626;abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d;5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f;e4c87208b89cf86e9f0584d1063a8e590e86e6dc92a2963fcfc5190bea64ad77c1b00446f39ab4e84f40370361ac1f2c79d913584db9f25bdd9d6a527453a8e849328757bd6a38eae1365a997fcbaf08af459f9ec572fea1a21a3a2994a9414f5337d0f8278bfd2b9adb5eacf6b70492bf4c1bb83ccbeb33ee2436f0a74863b64acb078bb3a1a0109e41b60c136c71ce64aa93efddf6db1cac587bed4441f6a34b33c5180a24e4b669689e82539428d9ecbe73ee8e45fb077088c1d837b16f814ddd8532161c29cb90732e1d16def707c1224c41040f01a526f1a1944eb85b52fddcd7801b1ba4c88e1339c0c16112f42ffb2d7d05a10152b2747346ad389ef89da26911506d53debd9091a355766fe3827a5826af45fa9566d1c7887ebdfe4050ebb12e4d9b4209396e6604d3c0579a921e5deb94110f89b72e855785548b946fd3ddc1d83041db4ba25fa7bd324a9aaeb360f2836a78bba284018452a076ea80d33f29005c44b69f95a1645c79bf64277e3dfcae4562cbd62c154cf4223fc19d82a598cee37c7bd0aa01701dde3fc8aeadf46ef74d72ff16bc4c6aa3ae4b0d8ee943ddc26b48c72be45f4d7b04fe03bc17f6ea2c4f137fbf619ce00c54db2edf2c284ebbfa77c49212b906c34a6cf6a0c4f3dea419eb01649a144b299a1514cbcea84c374ca0e8e5d96c6bb347f2add5c89ac76c57cd3831662c1e69eb464e6c41d9113dfc028fb470bc0b49da019a39a7892990a4c580ac0bb3c7a9a896fd802534e5c3e2a14ddca97a064024857dbeca8fe008632e7bfc5009fd92338392f2441776f9fa15b7e304b97932c15e7b1126f7038c99297ca0dd70ddc5e409d7730cd3d63fec5668a899e2077c7095629105bc578421343adefdf8aad3cc5a1294bfd81ee51a19d4c1926272d5a0d8b365125d7482cf841856350808cee631c3e02b3bbdc360dab688eda5b1a2de3f9dc0602aeffba073db5abcf27f6ba41f1babc42ff3257be7fcd95d58b2d1d74ba497f766136c552df6bc17d30861ed79b13b99d23d4cb41f4b180b5f6cd3ced4c31a84290e6b458aa37b5f0343db1352e37188b6febd98acfd34031685be79f0219d13a038daf0a25fd5ba66b836ac4716b0c157e790dcb7a3725a52bb32158c8ba506c0c41e31117ce216ff8bb8826789cb593bb035bf339d3a4a6e2f4369ed959f3358e94c8e05f916d9fae8a8b7db96ffcefd62a9bee5c009f255a2ccfee5f5dda2d83fce4b0a577b5bf016954c8f194d2cec61b9dd47231abcbec28b77f183127208c6f687287a1a6bf6477338c2ae44e3f89368f0f0c07dd4a33ec844ab3179ef49c8c63e1426aca9a516b85e77bd4e3866072b10dc1ee056798f38ae1cf1b5454d6d444ca00f7d9d43eaddda5b1337e49010ca484c0b7d264ee590ed0a0d277fe8267e768e5c54b4b1f3bc9dd6857849d091545b4742d45572c90680b6077a97075b09129e05c452d19ad8d83832b5c90c81dcc058fad109ecd1bcb6fc9850538dcb5e7dc205caf79bc136d42418a00293ca17f1bbd289d60c80a08977f311674b1457b4886fecc8b107dd51c9094e0287a839acdeb4b0c87524907e185f92973ecbfa94f90f50c07e2228de59f43ef56ed2cbf1da6505b810c4b532d15ef7650af97d5e3259fa72b457e8e7ac8cb6bc1687eeeb6743526eac6a92b75746cfbab9beb3afa9a2d80dd6a5b80d73727a8bc5377e64fa3c4562c961747ced26ed3099e3192e9483e9d89e3631f1abe44c02bcb601225fdd30448a19b04364c18959c0d3e6acfcf6775c345b1cda2ce379825942ffa992c9364d6e5efefd562aec150135d9a24c08ee8577d5a7194a9f4e43d937d62889fa64a14c43dbcfe0c2dd580c3aa214b9f35644379de6d1b4b5715c2a67d9c6ad4e1fd66e527b6c79f68cea073b012ee66cc90facd32b9bf2d654bb8882de316312b893894ef7d5e737a89196ec5cdda1d282058f7f792cf7ed6f53bfa3f0d29c5dcc11a03f15f95045bae9a2ad8fae5604492b3a7137a7b49d32ac95dbb36654dcffc11b350522b32f96a31f2ee8f57222dc1928a51b60de60b5d1cb36d6551129cb6cc853e950c490ea8183128e16af7b2e00ec40a00bfd84dcb09dcebd3a74374470632907002adbb2736d513f303a901a50b03cf0c6b2349e6cffe60f7626e6a124182a37acad7fea8cb7e482e5be5ad2a6a8c7df962ab4;e4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b;f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554;e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b;",
  "c3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952c;c3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952ce4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776bc3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952ce4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776bc3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952ce4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152bf3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776bc3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952ce4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152bf3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776bc3f9947a53cb2b3ebcd02c0000e7428e2714fef4907c81b72c9023e66214952ce4ac0c0b90241837ee9620dc053b523e94603dc9e34f513d290158be171ae886;6492b6c0648ba11475ba3a57d6301e97d4fdcc5bffb1eb778cd8168f6d228c22;a2739a796bc3e9c90f28ce6584093edeeca65d34dba4d5c6fcfeb3eb7f088155;",
  "a2739a796bc3e9c90f28ce6584093edeeca65d34dba4d5c6fcfeb3eb7f08815557686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323402;48acd5b6c0c44883321c48fba4b93deed83ea321214b14e53bf89587d09341a1;48acd5b6c0c44883321c48fba4b93deed83ea321214b14e53bf89587d09341a157686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323403;ef576617364a6db4c2a9c1bc101aaf294edcfea94a8dc091d8cb6af26824c82c;bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308;1e7418f3f6ca0374031d6ba49b20736dc6ea7011d6d7daf77963927fda0e11d6;3307bf60e05fce0d6690f69a02f7cdb924e27d63c60d85acd507aa8311e3c8ba;3307bf60e05fce0d6690f69a02f7cdb924e27d63c60d85acd507aa8311e3c8ba576869737065725261746368657402;",
  "c674e168c2ae180a24d4ebf5f251291dc95d505283f97c5e83e99ec08d92a459;5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33fa2739a796bc3e9c90f28ce6584093edeeca65d34dba4d5c6fcfeb3eb7f088155;23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3e;23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3ee1f2c0f23cdbb316da32ab9063b3f652f24ac6d065a0889afbc534bb1e4b9fd2;18346a153a2c046aea94c82d1d76a0f26db412552c3c254fa2b8e56cb0dc5855;913f0bcba314babf7928451d4e4aeeecbb793ffc23209e1529ad0d831c4a3682;604af7c9e180a1b4281d77750401955061abf372301aeca2dab69e0261cdb895;0101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b;",
  "dccbebb8e74a30a88457fe670e3a7d3d61f2bc44c40779e18950500788bd399d;55063c6fabea4b931f97ad343895fe7feae0b29be054d2ccb94ae04989ad5955;55063c6fabea4b931f97ad343895fe7feae0b29be054d2ccb94ae04989ad5955576869737065724d6573736167654b65797302;63114d59cf470117c5d4e0efe10f1af3c045a467bd09f7b369a1994496af9a55;63114d59cf470117c5d4e0efe10f1af3c045a467bd09f7b369a1994496af9a55576869737065724d6573736167654b65797303;09d7c65c45f210bf36f7638026fc3caf9901355ef75f1f75811b3987f5baadae;faac14178507ffe271a3859f04c6f05d;440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;",
  "05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;6ad186b4fe282b525f7d79b416010b1e70b4e526e6b9e47fb0edbb1ca0b6d051;6ad186b4fe282b52;440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f6016ad186b4fe282b52;277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc;2a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d;66c79f88b6622a6b4a83e9063fa8a3141961f892ac6c28d6dc01328b428fdc1e;",
  "2f526512b00096266d9481a724118efcd4392cfe310e8951eb19059f2b418909;b08f3221febf6be555791e53d86f3b368e690f7625b6c0a00bf1ea4d8bb40d9f;b08f3221febf6be555791e53d86f3b368e690f7625b6c0a00bf1ea4d8bb40d9f576869737065725261746368657402;8c00c1cf1a67d11ed6fe7ae04629472c057aeb679e12e2dc627a4e52692265c7;b2011fea63641694285c685ead44e0b5ed8682664b9aab84dc1b1c8e933bbe93;5007bcde1a5cdd32be03efa95a28b28a44765a136717ae0752fe4be2e5829ad6;01378dbed46b858e74ef97afb875fbed72d338c6f638b40985a977eee5bde959;92d9721d948c91aa3f584ab5e36f0af8c9a364c15142563675b232784611d37f;",
  "23590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24;4c17caaa1c9fb6606218b1075b2565c9fda3f32c335feeeecb11387488f4b871c007e051ff12197d62255f2bf76f8b60bee7d58273fb68bb5507c7651eb57b8af9d10957fde9f52387c05e8fd30478b3b369740ff77c67a55f911cee5555d3c64d52e3164b7e61a1085ab9d19bf3d6f18e00898add203b10706cf9dae4029a03625029ce4e04d969a5387548d0d35636f4b4e6e14f2408131688d18c8e5e7241196ff6b5ce7eae86fbf00b2b763e68ce0d3a0d772555d0c15d6c870c1eaaac24035717dba386caac06031f494a8d322396ba77b03dff1e823b2d4a035d0c1f15f241e7d8751f7c5467070cdd1ed3bea11f8420ec4c423542f7447bcaa2acbcb6d195d5711d7da5d5b8cafe7d72eadf976c3d99b108b090f25141e19b535f83ad6529274e9aa3566e2cd46fbb0ad4a0b06dc7e032da9c5d51e8f53a10fe5701d3d05c00746816f3e4835bf722af5a52f69d42555d3eac4f5b5951354bd3554591c661f40014480f398d298d8dc172a097da7362386fbf5f6353ba88110129f7fe89cea34f789026c73231b446d06b55b6c350b768913f24e80be46cd32d2da7239bc0f88663a2b75cecea39def13c76b5bbe8016c98c8eb172fd71a046bd20257368abcc644a86e5cbf82ced7efdd1650bcdaaae9fd6a365436a58848c5da856bc6f336979edba0df79d6e3c8544b08a7a50289cf8136fbafac921b84b8a37d4d28d8737a94d73fb165f70556b0ea676fc03981c3539d8f94cb930527b165a8c3d6265d87c06fafb3d477e778ff7bd08c637a530d12a6e4d64953860d11bf7df4eaf9b35f5c38bcabe56ce00646a3f056aa2698dcaeacc6fb894b0dcb436447d360379bb9ccfa3152dcd9096e2b8757b70f9c111ebb349159641fcad356b48b0bf7989f4af00ac9a78fab43174355986c38a32528dbc377f84b540f61739cba8516db2ee13adec9aa068636a0fe7cb155247945b4fea818a628b5243274dd646a98f1e6947fcfe812516602318a085c69e321337f48f64e44ae6d548687b25046d9368840fe4719a2a058c0ecfeb6921354023af3a1964fbf5fe709ee6d000228d4f514fa487112959d49c36da9ba82d35172b1061933970cb2c6739ca57a303a8a7e7462636e48170050be4337781e419163dd40f3bfd6b14c1f03f730864c48b388c19fd9321c051a907f176ceba7692de4b938c63946ac8abe1f428faf1b3940c9ea8d7c46c0012061c7d0beba480c860c7204722b1cbe9d1b9f1c9d39943ac4bfc4afb46c71191637f2edf440dbf08797631a239a56e51a0a74959ced6804491f1d536c2cd8c2e00e484bf71e2f93a3bb70a673b271537832475b8219c9e0401f96ff4b84d4ff704b0d741304d559f3e02232f9ffd9a8da4460323a6274b6ebd49557ea3d8f6fe7041d11edcceb66a23f2e1ad7f21694266e5aa33c72d1ddad6b848bd327f8c5fbb6d84968281bba6b486aa5404b8a25f7b2a74ae57861aed5c2dcbbea3b7483ab1ccc52efd4008609c30f8f53bf7f6928af7f535814baf1755b8d3e5559064ec7a9ab7bcd123132084e9bee98d3db59b666262e18bf8a5a007b57b97e55f85da73b6df82c8f93e46ef92fb1f4318308f0c9fe5691b1c3f364bf47c2d90ad85ab8f14f9ffdfd6e162ceab89e25c6f324baa530e75234487d1370c31040744c631629780a064dfc16484e2d98221dd34b245c84a1ba70931f2d3fa403b9a451c23e037f71932bdef3922c6dd91a033a397a17413203241c65f18dc34cf050f364c7ada592a3937baeb704032608c92dd78dca42124017a0dc58d555d2eaa721558d2354382cb70e7816a4489cfd8f9007bb692d8e62afbc0d19b4b135dd11fdc0a752011f000ce136914cbbc842511549293ec708a00f1056f908c30e8f809d83eb34410c0f0c59b739e6ed05a935642bec25608787517958e3412eca82042062d5610a8babf05699439646171ddebae542a319ebe8d29638ee87a1bdc338282d594221411e564ffef293a3836270a4cfb607a9e751acdf9d6f1070d7ffffdcd0e965930464a55e8a521fde210e232e16c2bd2227b39e2a3eecd748174ec141b751709d0843f18d894808999d4e5f95cea0f0926b9a50c0f57c28481cb8114986cc0da144e0ab17d46c4feff8010deff7bb4029a27db1a6d24a30f6b287d0f17f7be2e31f38621af4078afb82adb2d56991f32758b4eb98a0;0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;61a2b2e094fc44e7960913e14b89560c5c3abd6b802f441e4da44791e603d065;bf8e60643213b60ea4265b5128092837461f7a9e30721350dfd6273f1bb2b546;f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e;f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;bf8e60643213b60ea4265b5128092837461f7a9e30721350dfd6273f1bb2b546f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;",
  "61a2b2e094fc44e7960913e14b89560c5c3abd6b802f441e4da44791e603d065bf8e60643213b60ea4265b5128092837461f7a9e30721350dfd6273f1bb2b546f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b61a2b2e094fc44e7960913e14b89560c5c3abd6b802f441e4da44791e603d065bf8e60643213b60ea4265b5128092837461f7a9e30721350dfd6273f1bb2b546f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b61a2b2e094fc44e7960913e14b89560c5c3abd6b802f441e4da44791e603d065bf8e60643213b60ea4265b5128092837461f7a9e30721350dfd6273f1bb2b546f2b1748429fe120d343db638fd94f80638a5655183694e4bff6211d62e3eb94e0ba8f78f8f02aa770b882104d6e306e15a3d3f04a12009747f2d7010382315cd;e8544dd71bacdd71787a9fa2226b667bb8e4d2da451a545bc6e74b8991c64914;e4dcb34e0f253b1e216c6cddf2f773676b1bee7f44c8210904a8743110b5e1fb;e4dcb34e0f253b1e216c6cddf2f773676b1bee7f44c8210904a8743110b5e1fb57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323402;750f63ec90e459a4fff69b2b8891db1044bfaae0c10f3d149134f208f7917305;750f63ec90e459a4fff69b2b8891db1044bfaae0c10f3d149134f208f791730557686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d3130323403;",
  "bf6de29836d85091c3bbcedffd582e3cb11dad8e1932cd2cf47b9e7729a16331;cb2d5b3090d7a5ae9bc7e3878e2c78d83c6eb0953ce27e6dadb11038afaad349;3bf8a66eebb8166dde3e9f2512d4460c315d169411fc53ff3ebd0b5efbc3d4b7;f74cda3734fc18c377dafd1c206dcd329f68567fd11174405e029e927fd5935e;f74cda3734fc18c377dafd1c206dcd329f68567fd11174405e029e927fd5935e576869737065725261746368657402;582ef610826649ae730a07d2075e9716eecf484520eb7d0066c09fd6cf83535d;23590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24e4dcb34e0f253b1e216c6cddf2f773676b1bee7f44c8210904a8743110b5e1fb;355a21fc8b8f99ed754dc20b605d68eac09dd2797399877b1fdf923813289a4b;",
  "355a21fc8b8f99ed754dc20b605d68eac09dd2797399877b1fdf923813289a4b09dac2f6ea359b75e4d8d3adcdfc3560629ddbd0a4bf173d798f6779f5de99f5;02e46b9bddc529a09415df72342f1482c9865f35f097b1241d9a197cc711103b;60cccdcb6e12e1a7c3515e2f68a15abf4578b5369d15f234ce38c85a91388701;87ed3b5bfa04032789990b4ea92c53ed74b0fd71c28bc2a4bc3dfbc0c10a4da1;010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c96;8da40352727d58931c18df3ce21cc47e80ab5542eaf2fa831447a69e3b437dc9;1e131dae6f15c0d3c86d89d044dbdb73621cbc661f3de31b3bfdbf321ad8278f;1e131dae6f15c0d3c86d89d044dbdb73621cbc661f3de31b3bfdbf321ad8278f576869737065724d6573736167654b65797302;",
  "8443b9842b03abbbeb3c1193a9952727d65dcd2cdf0a39fe735f4304ac4d0282;8443b9842b03abbbeb3c1193a9952727d65dcd2cdf0a39fe735f4304ac4d0282576869737065724d6573736167654b65797303;35e17503760d53d086e346104526fd2e6a331ca6d2ff1594ffbbfc9bb84c6c42;c0d8c3af7169e6a5e2e6aad39abf4b5b;440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;b1e86b58295afb953d5ad0a16fbc027ce08a3bb551832219194ef1bdbc9408a6;",
  "b1e86b58295afb95;440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601b1e86b58295afb95;d7d7d7d7b68f5edbf59edd66de3e47481d046db0340b3f38e48085473eae9131;d7d7d7d72be739fbb6e65e0041bd1dcbb3518d03ed616eedcfa3bb3483b7f1da;d7d7d7d72be739fbb6e65e0041bd1dcbb3518d03ed616eedcfa3bb3483b7f1da576869737065724d6573736167654b65797302;d7d7d7d7e44482cfb5ee117e4d573e0e10a1d22faeca4b2262e47cd217a59db7;d7d7d7d7e44482cfb5ee117e4d573e0e10a1d22faeca4b2262e47cd217a59db7576869737065724d6573736167654b65797303;d7d7d7d74903452921fc7d1382f4853a13a99d51a22068e7c11423fe540eb978;",
  "05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210faac14178507ffe271a3859f04c6f05d2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf98b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;d7d7d7d710bcbf84d251a5c5e85623e0a175cbae771dc27031c8e47a30cd0565;d7d7d7d710bcbf84;d7d7d7d7511a9b02891faae513381c50a77d768212e08b6b1a810f8d809bfd10;d7d7d7d7f48a868fd116a7c6255f596ed78bfc4d127c4c4f266e4b206fd64477;d7d7d7d7f48a868fd116a7c6255f596ed78bfc4d127c4c4f266e4b206fd64477576869737065724d6573736167654b65797302;d7d7d7d7d2e4cdaf3e7f5d15f6d8c5df138b5aa735352d25eff3fd8804d90ab8;",
  "d7d7d7d7d2e4cdaf3e7f5d15f6d8c5df138b5aa735352d25eff3fd8804d90ab8576869737065724d6573736167654b65797303;d7d7d7d71b797b07557013dad0b68efffce2a074e6b2b1942bf35b6223906ad2;05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;d7d7d7d757b225211060d18ae946921408125e0d75d675d62ace4a904a9ed9f5;d7d7d7d757b22521;d7d7d7d76cfc6f634c163f3583c1e58d3bcb9b72af879d5234aeb645bc07cd9e;d7d7d7d75495a37b8c7e7175c82ca4cacf7b900d7268030e83cec16d1a087d60;",
  "d7d7d7d75495a37b8c7e7175c82ca4cacf7b900d7268030e83cec16d1a087d60576869737065724d6573736167654b65797302;d7d7d7d7d75b621616c9b2b1bbb41d8f5613e054b8529fc052a31b8511137cee;d7d7d7d7d75b621616c9b2b1bbb41d8f5613e054b8529fc052a31b8511137cee576869737065724d6573736167654b65797303;d7d7d7d70636b8fe1dd2b33f387adce2cca42390cbca2685cbcb6bdcdb29e120;05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c05f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62440a210523590ef17c3fa9250663a33db8c46cb64aedf2b720ae128c153b71be7d969d24100018002210c0d8c3af7169e6a5e2e6aad39abf4b5b2a25010101010086585a4c2f55a4a2d58aee56ab52dc3785628fa448e634e478c8dc866adf8c963224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601;d7d7d7d7bc940939bc0518d948168b85707cdde4cb0035c38ae497eeca1f3bad;d7d7d7d7bc940939;"
  ]

def dagOp (id : Nat) : DagOp := dagOpTree.get id
def dagBytes (id : Nat) : HwBytes := dagBytesTree.get id

private theorem dag_nodes_ok_chunk0 : ((List.range' 0 50).all fun id => dagNodeOk dagOp dagBytes id) = true := by
  decide +kernel
private theorem dag_nodes_ok_chunk1 : ((List.range' 50 50).all fun id => dagNodeOk dagOp dagBytes id) = true := by
  decide +kernel
private theorem dag_nodes_ok_chunk2 : ((List.range' 100 50).all fun id => dagNodeOk dagOp dagBytes id) = true := by
  decide +kernel
private theorem dag_nodes_ok_chunk3 : ((List.range' 150 50).all fun id => dagNodeOk dagOp dagBytes id) = true := by
  decide +kernel

theorem dag_nodes_ok : ∀ id < dagSize, dagNodeOk dagOp dagBytes id = true := by
  intro id hid
  by_cases h50 : id < 50
  · exact List.all_eq_true.mp dag_nodes_ok_chunk0 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · by_cases h100 : id < 100
    · exact List.all_eq_true.mp dag_nodes_ok_chunk1 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · by_cases h150 : id < 150
      · exact List.all_eq_true.mp dag_nodes_ok_chunk2 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp dag_nodes_ok_chunk3 id (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

structure TrialRow where
  salt : Nat
  seed : Nat
  prk : Nat
  ck : Nat
  c2 : Nat
  mkey : Nat
  c3 : Nat
  iv : Nat
  cm1 : Nat
  cm2 : Nat
  hm : Nat
  mac : Nat

def TrialRowOk (pik mik w : Nat) (r : TrialRow) : Prop :=
  (r.prk < dagSize ∧ dagOp r.prk = .kdf r.salt r.seed) ∧
  (r.ck < dagSize ∧ dagOp r.ck = .kdf r.prk id_wmkInfo1) ∧
  (r.c2 < dagSize ∧ dagOp r.c2 = .concat r.ck id_wmkInfo2) ∧
  (r.mkey < dagSize ∧ dagOp r.mkey = .kdf r.prk r.c2) ∧
  (r.c3 < dagSize ∧ dagOp r.c3 = .concat r.mkey id_wmkInfo3) ∧
  (r.iv < dagSize ∧ dagOp r.iv = .kdf r.prk r.c3) ∧
  (r.cm1 < dagSize ∧ dagOp r.cm1 = .concat mik w) ∧
  (r.cm2 < dagSize ∧ dagOp r.cm2 = .concat pik r.cm1) ∧
  (r.hm < dagSize ∧ dagOp r.hm = .kdf r.mkey r.cm2) ∧
  (r.mac < dagSize ∧ dagOp r.mac = .trunc8 r.hm)

def trow2_zero : TrialRow := { salt := 7, seed := 101, prk := 170, ck := 171, c2 := 172, mkey := 173, c3 := 174, iv := 175, cm1 := 176, cm2 := 177, hm := 178, mac := 179 }
def trow2_s0   : TrialRow := { salt := 102, seed := 101, prk := 104, ck := 105, c2 := 106, mkey := 107, c3 := 108, iv := 109, cm1 := 112, cm2 := 113, hm := 114, mac := 115 }
def trow5_zero : TrialRow := { salt := 7, seed := 154, prk := 180, ck := 181, c2 := 182, mkey := 183, c3 := 184, iv := 185, cm1 := 186, cm2 := 187, hm := 188, mac := 189 }
def trow5_s0   : TrialRow := { salt := 102, seed := 154, prk := 190, ck := 191, c2 := 192, mkey := 193, c3 := 194, iv := 195, cm1 := 196, cm2 := 197, hm := 198, mac := 199 }
def trow5_s1   : TrialRow := { salt := 155, seed := 154, prk := 157, ck := 158, c2 := 159, mkey := 160, c3 := 161, iv := 162, cm1 := 165, cm2 := 166, hm := 167, mac := 168 }

theorem trow2_zero_ok : TrialRowOk id_ikASer id_ikBSer id_wire0 trow2_zero :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem trow2_s0_ok : TrialRowOk id_ikASer id_ikBSer id_wire0 trow2_s0 :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem trow5_zero_ok : TrialRowOk id_ikASer id_ikBSer id_wire1 trow5_zero :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem trow5_s0_ok : TrialRowOk id_ikASer id_ikBSer id_wire1 trow5_s0 :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem trow5_s1_ok : TrialRowOk id_ikASer id_ikBSer id_wire1 trow5_s1 :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
   ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem wire0_append_mac0_eq_p2 : dagBytes id_wire0 ++ dagBytes id_m0m_mac = p2.message := by decide +kernel
theorem wire1_append_mac1_eq_p5 : dagBytes id_wire1 ++ dagBytes id_m1m_mac = p5.message := by decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
