/-
Copyright (c) 2026 Kevin Wilson. All rights reserved.
Part of verified-lmfdb.
Authors: Kevin Wilson
-/
module

public import VerifiedLmfdb.Tactic.CertifyEC

/-! # Global minimality with a 64-bit discriminant prime -/

public section
namespace VerifiedLmfdbTests.PrattMinimality

certify_ec Curve from_json_string r#"{
  "ainvs":[0,0,1,0,4611686018427387889],
  "absD":9187623906865338454739787781819110354723,
  "minimality":{
    "primes":[3,3,3,18446744073709551557,18446744073709551557],
    "pratt":[
      {"prime":15331,"root":2,"factors":[[2,1],[3,1],[5,1],[7,1],[73,1]]},
      {"prime":5594472617641,"root":13,"factors":[[2,3],[3,1],[5,1],[1427,1],[2131,1],[15331,1]]},
      {"prime":18446744073709551557,"root":2,
       "factors":[[2,2],[11,1],[137,1],[547,1],[5594472617641,1]]}
    ]
  }
}"#

certify_ec NullPratt from_json_string r#"{
  "ainvs":[0,1,0,0,4],
  "minimality":{"primes":[2,2,2,2,2,2,2,2,2,2,7],"pratt":null}
}"#

example : NullPratt.witness.minimalityPratt = none := rfl

example : NullPratt.certificate.minimalWeierstrassEquation.isSome = true := rfl

certify_ec EmptyPratt from_json_string r#"{
  "ainvs":[0,1,0,0,4],
  "minimality":{"primes":[2,2,2,2,2,2,2,2,2,2,7],"pratt":[]}
}"#

example : EmptyPratt.witness.minimalityPratt = some [] := rfl

example : EmptyPratt.certificate.minimalWeierstrassEquation.isSome = true := rfl

end VerifiedLmfdbTests.PrattMinimality
