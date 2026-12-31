import LeeYangHadamardGap

namespace LeeYangHadamardCorrect

/-- Alias of the corrected order-one factorization contract in the December 24
recovered checkpoint. Its real-axis premise is necessary: without it exp(i*z)
satisfies the remaining assumptions but has a nonreal slope. -/
abbrev CorrectOrderOneFactorization : Prop := LeeYangHadamardGap.OrderOneFactorization

end LeeYangHadamardCorrect
