import Atlas.Areas
import Atlas.Approximation
import Atlas.Discovery
import Atlas.Extremal
import Atlas.Fluids
import Atlas.Formalization
import Atlas.Langlands
import Atlas.Packing
import Atlas.Primes

namespace Packing

def select (candidates : List (List Point)) :=
  Discovery.search (check 4 1) List.length candidates

theorem selected_optimal_iff (xs : List (List Point)) :
    (∃ ps, select xs = some ps ∧ ps.length = 4) ↔
      ∃ ys ∈ xs, ys.Perm corners := by
  constructor
  · rintro ⟨ps,h,len⟩
    unfold select at h
    obtain ⟨mem,ok,_⟩ := Discovery.search_spec h
    exact ⟨ps,mem,unique_four ok len⟩
  · rintro ⟨ys,mem,perm⟩
    obtain ⟨ok,len⟩ := (optimal_iff ys).mpr perm
    cases h : select xs with
    | none =>
      have fail := (Discovery.search_none (check 4 1) List.length xs).mp h ys mem
      exact False.elim (Bool.noConfusion (ok.symm.trans fail))
    | some ps =>
      unfold select at h
      obtain ⟨_,pass,maximum⟩ := Discovery.search_spec h
      have low := maximum ys mem ok
      exact ⟨ps,rfl,Nat.le_antisymm (upper_four pass) (len ▸ low)⟩

end Packing
