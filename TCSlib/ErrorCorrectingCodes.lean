/-
Copyright (c) 2026 TCSlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TCSlib.ErrorCorrectingCodes.Basic
import TCSlib.ErrorCorrectingCodes.SingletonBound
import TCSlib.ErrorCorrectingCodes.HammingBound
import TCSlib.ErrorCorrectingCodes.Entropy
import TCSlib.ErrorCorrectingCodes.LinearCodes
import TCSlib.ErrorCorrectingCodes.GilbertVarshamov
import TCSlib.ErrorCorrectingCodes.ListDecoding
import TCSlib.ErrorCorrectingCodes.QuantumSingleton
import TCSlib.ErrorCorrectingCodes.QuantumHamming
import TCSlib.ErrorCorrectingCodes.JohnsonBound
import TCSlib.ErrorCorrectingCodes.MRRW

/-!
# Error-Correcting Codes

Classical and quantum bounds on error-correcting codes: Hamming distance and balls, the
Singleton, Hamming, Gilbert–Varshamov, Johnson and MRRW bounds, list decoding, and the quantum
Singleton and Hamming bounds.

## Contents

- `ErrorCorrectingCodes.Basic`: codes, Hamming distance and weight, minimum distance, Hamming balls
- `ErrorCorrectingCodes.SingletonBound`: the Singleton bound
- `ErrorCorrectingCodes.HammingBound`: Hamming-ball volume and the Hamming (sphere-packing) bound
- `ErrorCorrectingCodes.Entropy`: q-ary entropy and asymptotic Hamming-ball volume bounds
- `ErrorCorrectingCodes.LinearCodes`: linear codes, minimum weight, and the uniformity lemma
- `ErrorCorrectingCodes.GilbertVarshamov`: the Gilbert–Varshamov bound for random linear codes
- `ErrorCorrectingCodes.ListDecoding`: list decodability and the list-decoding capacity theorem
- `ErrorCorrectingCodes.QuantumSingleton`: the quantum Singleton bound
- `ErrorCorrectingCodes.QuantumHamming`: the quantum Hamming bound
- `ErrorCorrectingCodes.JohnsonBound`: the binary Johnson bound
- `ErrorCorrectingCodes.MRRW`: the McEliece–Rodemich–Rumsey–Welch bound (contains `sorry`)
-/
