import OMAReductions.R_oeis_a247602_R1

-- Credit: @rautej1
/-!
Use the witnesses in @tsalderton-source's first proof (PR #39686). Replace its
Legendre counting argument with a primorial test. A composite smaller than
418² has a prime factor at most 417, so after 417 a single gcd recognizes
primes. Cumulative counts at checkpoints certify the two larger witnesses.
-/

namespace CompactPrimeCounting
open Nat

private def mask : ℕ := 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911314610

private theorem mask_dvd : mask ∣ Nat.factorial 417 := by decide +kernel

private theorem covers (p : Fin 418) : p.val.Prime → p.val ∣ mask := by
  revert p
  decide +kernel

private def smallPrime (d b x : ℕ) : Bool :=
  if x ≤ d then decide x.Prime else x.gcd b == 1

private theorem smallPrime_eq {x : ℕ} (hx : x < 418^2) :
    smallPrime 417 mask x = decide x.Prime := by
  unfold smallPrime
  split_ifs with hs
  · rfl
  by_cases hp : x.Prime
  · simpa [hp] using ((hp.coprime_factorial_of_lt (by omega : 417 < x)).coprime_dvd_right mask_dvd).gcd_eq_one
  have hq := Nat.minFac_prime (by omega : x ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x)
    (covers ⟨x.minFac, by nlinarith⟩ hq)
  have hne : x.gcd mask ≠ 1 := fun e ↦ hq.not_dvd_one (e ▸ hd)
  simp [hp, hne]

private def scan : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | k+1, x, c =>
    if smallPrime 417 mask (x+1) then scan k (x+1) (c+1) else scan k (x+1) c

private theorem scan_correct (k x : ℕ) (hx : x+k < 418^2) :
    scan k x x.primeCounting = (x+k).primeCounting := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hs : (x+1).primeCounting = x.primeCounting + if (x+1).Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime (x+1)
    have h := ih (x+1) (by omega)
    rw [show x+1+k = x+(k+1) by omega] at h
    rw [scan, smallPrime_eq (by omega)]
    by_cases hp : (x+1).Prime <;> simpa [hp, hs] using h

private theorem checkpoints (N : ℕ)
    (t : ℕ → ℕ × ℕ) (h0 : t 0 = (0,0))
    (steps : ∀ j < N, let a := t j; let z := t (j+1);
      a.1 ≤ z.1 ∧ z.1 < 418^2 ∧ scan (z.1-a.1) a.1 a.2 = z.2) :
    ∀ j ≤ N, (t j).1.primeCounting = (t j).2 := by
  intro j hj
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    obtain ⟨hl,hh,hc⟩ := steps j (by omega)
    have he : (t j).1 + ((t (j+1)).1 - (t j).1) = (t (j+1)).1 := by omega
    rw [← ih (by omega), scan_correct _ _ (by omega), he] at hc
    exact hc


private def table : Array (ℕ × ℕ) := #[
  (0, 0), (4096, 564), (8192, 1028), (12288, 1469), (16384, 1900),
  (20480, 2312), (24576, 2725), (28672, 3124), (32768, 3512), (36864, 3908),
  (40960, 4288), (45056, 4678), (49152, 5051), (53248, 5432), (57344, 5814),
  (61440, 6179), (65536, 6542), (69632, 6906), (73728, 7281), (77824, 7649),
  (80410, 7872), (81920, 8009), (86016, 8363), (90112, 8727), (94208, 9087),
  (98304, 9439), (102400, 9805), (106496, 10151), (110592, 10499), (114688, 10846),
  (118784, 11196), (122880, 11554), (126976, 11900), (131072, 12251), (135168, 12589),
  (139264, 12941), (143360, 13289), (147456, 13631), (151552, 13982), (155648, 14327),
  (159744, 14662), (163840, 14999), (167936, 15334), (172032, 15670), (174570, 15880)]
private def tab (j : ℕ) := table[j]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows (j : ℕ) (hj : j < 44) :
    let a := tab j; let z := tab (j+1)
    a.1 ≤ z.1 ∧ z.1 < 418^2 ∧ scan (z.1-a.1) a.1 a.2 = z.2 := by
  interval_cases j <;> decide +kernel

private theorem counts : Nat.primeCounting 80410 = 7872 ∧
    Nat.primeCounting 174570 = 15880 := by
  have h := checkpoints 44 tab (by decide) rows
  exact ⟨h 20 (by decide), h 44 (by decide)⟩

end CompactPrimeCounting

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a247602_R1.H1 := by
  obtain ⟨pi10, pi11⟩ := CompactPrimeCounting.counts
  intro n hn hN
  interval_cases n
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨91, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide +kernel⟩
  · exact ⟨1, by decide, by decide +kernel⟩
  · refine ⟨8041, by decide, ?_⟩
    change Nat.primeCounting 80410 = Nat.totient (83 * 97)
    rw [pi10, Nat.totient_mul (by decide : Nat.Coprime 83 97),
      Nat.totient_prime (by norm_num : Nat.Prime 83), Nat.totient_prime (by norm_num : Nat.Prime 97)]
  · refine ⟨15870, by decide, ?_⟩
    change Nat.primeCounting 174570 = Nat.totient 15881
    rw [pi11, Nat.totient_prime (by norm_num : Nat.Prime 15881)]


