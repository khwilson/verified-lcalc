/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Exact terminal Tamagawa replays

Most equations and model changes below come from TauCeti's `TateAlgorithm.WorkedExamples`
at revision `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. The verifier checks each submitted
change and residue witness independently of the worked examples' proofs.
-/

@[expose] public section

namespace VerifiedLmfdbTests.TamagawaTerminal

certify_ec Roster24 from_json_string
  r#"{
    "ainvs": [0,-1,0,-4,4], "minimality": [2,2,2,2,2,2,2,2,3,3],
    "bad_primes": [2,3], "tamagawa_product": 8,
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
       "u": 1, "r": 0, "s": 1, "t": 2,
       "residue": {"root":0}},
      {"prime": 3, "tamagawa_number": 2, "kodaira_symbol": 6,
       "u": 1, "r": 1, "s": 0, "t": 0}
    ]
  }"#

certify_ec Partial24 from_json_string
  r#"{
    "ainvs": [0,-1,0,-4,4],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 4, "kodaira_symbol": -5,
       "u": 1, "r": 0, "s": 1, "t": 2,
       "residue": {"root":0}}
    ]
  }"#

certify_ec Roster32 from_json_string
  r#"{
    "ainvs": [0,0,0,-11,-14], "minimality": [2,2,2,2,2,2,2,2,2], "bad_primes": [2],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 1, "kodaira_symbol": -1,
       "u": 1, "r": 1, "s": 1, "t": 0,
       "residue": {"roots":[],"bezout_left":[1],"bezout_right":[0,1]}}
    ]
  }"#

certify_ec CubicRoots5 from_json_string
  r#"{
    "ainvs": [0,0,0,-25,0],
    "terminal_tamagawa": [
      {"prime": 5, "tamagawa_number": 4, "kodaira_symbol": -1,
       "u": 1, "r": 0, "s": 0, "t": 0,
       "residue": {"roots":[0,1,4],"bezout_left":[1],"bezout_right":[]}}
    ]
  }"#

certify_ec Good2 from {
  equation := ⟨0, -1, 1, -7820, -263580⟩
  terminalTamagawa := some [⟨2, 1, 1, 0, 0, 0, .I 0, none⟩]
}

certify_ec Multiplicative11 from_json_string
  r#"{
    "ainvs": [0,-1,1,-7820,-263580],
    "terminal_tamagawa": [
      {"prime": 11, "tamagawa_number": 1, "kodaira_symbol": 5,
       "u": 1, "r": 5, "s": 0, "t": 5}
    ]
  }"#

certify_ec Split11 from_json_string
  r#"{
    "ainvs": [0,-1,1,-10,-20],
    "terminal_tamagawa": [
      {"prime": 11, "tamagawa_number": 5, "kodaira_symbol": 9,
       "u": 1, "r": 5, "s": 0, "t": 5,
       "residue": {"root":5}}
    ]
  }"#

certify_ec ScaleUnit7 from_json_string
  r#"{
    "ainvs": [1,0,1,-11,12],
    "terminal_tamagawa": [
      {"prime": 7, "tamagawa_number": 2, "kodaira_symbol": 6,
       "u": 2, "r": 0, "s": 0, "t": 3}
    ]
  }"#

certify_ec EvenAndNonsplit from_json_string
  r#"{
    "ainvs": [1,-1,0,315,1066],
    "terminal_tamagawa": [
      {"prime": 3, "tamagawa_number": 2, "kodaira_symbol": -6,
       "u": 1, "r": 2, "s": 1, "t": 26,
       "residue": {"roots":[],"bezout_left":[1],"bezout_right":[0,2]}},
      {"prime": 5, "tamagawa_number": 2, "kodaira_symbol": 12,
       "u": 1, "r": 3, "s": 0, "t": 1,
       "residue": {"roots":[],"bezout_left":[2],"bezout_right":[3,1]}}
    ]
  }"#

certify_ec TypeII from_json_string
  r#"{
    "ainvs": [0,0,1,0,0],
    "terminal_tamagawa": [
      {"prime": 3, "tamagawa_number": 1, "kodaira_symbol": 2,
       "u": 1, "r": 2, "s": 0, "t": 1,
       "residue": null}
    ]
  }"#

certify_ec TypeIII from_json_string
  r#"{
    "ainvs": [0,-1,0,1,0],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 2, "kodaira_symbol": 3,
       "u": 1, "r": 1, "s": 0, "t": 1}
    ]
  }"#

certify_ec TypeIV from_json_string
  r#"{
    "ainvs": [0,1,0,-1,0],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 3, "kodaira_symbol": 4,
       "u": 1, "r": 1, "s": 0, "t": 1,
       "residue": {"root":0}}
    ]
  }"#

certify_ec TypeIVStar from_json_string
  r#"{
    "ainvs": [0,1,0,-36,-140],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 1, "kodaira_symbol": -4,
       "u": 1, "r": 0, "s": 1, "t": 2,
       "residue": {"roots":[],"bezout_left":[],"bezout_right":[1]}}
    ]
  }"#

certify_ec TypeIIIStar from_json_string
  r#"{
    "ainvs": [0,-1,0,-24,-36],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 2, "kodaira_symbol": -3,
       "u": 1, "r": 2, "s": 1, "t": 4}
    ]
  }"#

certify_ec TypeIIStar from_json_string
  r#"{
    "ainvs": [0,-1,0,-384,-2772],
    "terminal_tamagawa": [
      {"prime": 2, "tamagawa_number": 1, "kodaira_symbol": -2,
       "u": 1, "r": 2, "s": 1, "t": 4}
    ]
  }"#

end VerifiedLmfdbTests.TamagawaTerminal
