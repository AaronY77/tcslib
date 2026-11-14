import TCSlib.ErrorCorrectingCodes.SingletonBound
#check @ErrorCorrectingCodes.Codeword.singleton_bound
open ErrorCorrectingCodes.Codeword in
example (C : Code 3 Bool) (h : distance C 2) : C.card ≤ 2 ^ (3 - 2 + 1) := by
  simpa using singleton_bound C 2 h inferInstance
