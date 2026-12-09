import OMAStatements.S_oeis_a046363

/-! Credit: @rautej1. Uniqueness of prime factorization transfers the length
and sum of the three Goldbach summands to the factor list of their product. -/
open OMA.S_oeis_a046363

theorem OMA.solution : type_of% @OMA.S_oeis_a046363.main := by
  intro G
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨l, hl, h⟩ := Nat.exists_infinite_primes (B+6)
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := G l (h.odd_of_ne_two (by omega)) (by omega)
  have f := Nat.primeFactorsList_unique (l := [p,q,r]) (n := p*q*r)
    (by simp [mul_assoc]) (by simpa using And.intro hp (And.intro hq hr))
  have pq := Nat.add_le_mul hp.two_le hq.two_le
  have lo := Nat.add_le_mul (by have := hp.two_le; omega : 2 ≤ p*q) hr.two_le
  have len : (p*q*r).primeFactorsList.length = 3 := f.length_eq.symm
  refine ⟨p*q*r, ⟨⟨by omega, ?_, ?_⟩,len⟩,by omega⟩
  · intro hm
    simp [Nat.primeFactorsList_prime hm] at len
  · simpa [← f.sum_eq, he, add_assoc] using h
