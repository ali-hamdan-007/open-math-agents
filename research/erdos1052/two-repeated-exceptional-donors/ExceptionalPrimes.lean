import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! Lucas certificates for the prime paths at the exceptional Fermat seed. -/
namespace Erdos1052ExceptionalPrimes

theorem prime_11 : Nat.Prime 11 := by norm_num
theorem prime_13 : Nat.Prime 13 := by norm_num
theorem prime_17 : Nat.Prime 17 := by norm_num
theorem prime_41 : Nat.Prime 41 := by norm_num
theorem prime_73 : Nat.Prime 73 := by norm_num
theorem prime_151 : Nat.Prime 151 := by norm_num
theorem prime_257 : Nat.Prime 257 := by norm_num
theorem prime_431 : Nat.Prime 431 := by norm_num
theorem prime_521 : Nat.Prime 521 := by norm_num
theorem prime_911 : Nat.Prime 911 := by norm_num
theorem prime_1601 : Nat.Prime 1601 := by norm_num
theorem prime_2 : Nat.Prime 2 := by norm_num
theorem prime_3 : Nat.Prime 3 := by norm_num
theorem prime_26113 : Nat.Prime 26113 := by
  apply lucas_primality 26113 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 26113-1 = (2^9) * (3^1) * (17^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
    reduce_mod_char <;> decide
theorem prime_29 : Nat.Prime 29 := by norm_num
theorem prime_59393 : Nat.Prime 59393 := by
  apply lucas_primality 59393 5 (by reduce_mod_char)
  intro q hq hd
  rw [show 59393-1 = (2^11) * (29^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
    reduce_mod_char <;> decide
theorem prime_31 : Nat.Prime 31 := by norm_num
theorem prime_74897 : Nat.Prime 74897 := by
  apply lucas_primality 74897 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 74897-1 = (2^4) * (31^1) * (151^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
    reduce_mod_char <;> decide
theorem prime_5849 : Nat.Prime 5849 := by norm_num
theorem prime_11699 : Nat.Prime 11699 := by
  apply lucas_primality 11699 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 11699-1 = (2^1) * (5849^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5849 hd
    reduce_mod_char <;> decide
theorem prime_23399 : Nat.Prime 23399 := by
  apply lucas_primality 23399 17 (by reduce_mod_char)
  intro q hq hd
  rw [show 23399-1 = (2^1) * (11699^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_11699 hd
    reduce_mod_char <;> decide
theorem prime_8985217 : Nat.Prime 8985217 := by
  apply lucas_primality 8985217 5 (by reduce_mod_char)
  intro q hq hd
  rw [show 8985217-1 = (2^7) * (3^1) * (23399^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_23399 hd
    reduce_mod_char <;> decide
theorem prime_5 : Nat.Prime 5 := by norm_num
theorem prime_167116801 : Nat.Prime 167116801 := by
  apply lucas_primality 167116801 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 167116801-1 = (2^17) * (3^1) * (5^2) * (17^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
    reduce_mod_char <;> decide
theorem prime_167772161 : Nat.Prime 167772161 := by
  apply lucas_primality 167772161 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 167772161-1 = (2^25) * (5^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
theorem prime_6101 : Nat.Prime 6101 := by norm_num
theorem prime_12203 : Nat.Prime 12203 := by
  apply lucas_primality 12203 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 12203-1 = (2^1) * (6101^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_6101 hd
    reduce_mod_char <;> decide
theorem prime_187438081 : Nat.Prime 187438081 := by
  apply lucas_primality 187438081 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 187438081-1 = (2^10) * (3^1) * (5^1) * (12203^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_12203 hd
    reduce_mod_char <;> decide
theorem prime_23 : Nat.Prime 23 := by norm_num
theorem prime_9431 : Nat.Prime 9431 := by
  apply lucas_primality 9431 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 9431-1 = (2^1) * (5^1) * (23^1) * (41^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
    reduce_mod_char <;> decide
theorem prime_2317762561 : Nat.Prime 2317762561 := by
  apply lucas_primality 2317762561 29 (by reduce_mod_char)
  intro q hq hd
  rw [show 2317762561-1 = (2^14) * (3^1) * (5^1) * (9431^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_9431 hd
    reduce_mod_char <;> decide
theorem prime_7 : Nat.Prime 7 := by norm_num
theorem prime_1367 : Nat.Prime 1367 := by norm_num
theorem prime_41011 : Nat.Prime 41011 := by
  apply lucas_primality 41011 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 41011-1 = (2^1) * (3^1) * (5^1) * (1367^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_1367 hd
    reduce_mod_char <;> decide
theorem prime_1722463 : Nat.Prime 1722463 := by
  apply lucas_primality 1722463 5 (by reduce_mod_char)
  intro q hq hd
  rw [show 1722463-1 = (2^1) * (3^1) * (7^1) * (41011^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_41011 hd
    reduce_mod_char <;> decide
theorem prime_6889853 : Nat.Prime 6889853 := by
  apply lucas_primality 6889853 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 6889853-1 = (2^2) * (1722463^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_1722463 hd
    reduce_mod_char <;> decide
theorem prime_2709200437249 : Nat.Prime 2709200437249 := by
  apply lucas_primality 2709200437249 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 2709200437249-1 = (2^17) * (3^1) * (6889853^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_6889853 hd
    reduce_mod_char <;> decide
theorem prime_139 : Nat.Prime 139 := by norm_num
theorem prime_97 : Nat.Prime 97 := by norm_num
theorem prime_264811 : Nat.Prime 264811 := by
  apply lucas_primality 264811 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 264811-1 = (2^1) * (3^1) * (5^1) * (7^1) * (13^1) * (97^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
    reduce_mod_char <;> decide
theorem prime_1598335132922881 : Nat.Prime 1598335132922881 := by
  apply lucas_primality 1598335132922881 14 (by reduce_mod_char)
  intro q hq hd
  rw [show 1598335132922881-1 = (2^10) * (3^1) * (5^1) * (11^1) * (139^1) * (257^1) * (264811^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_257 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_264811 hd
    reduce_mod_char <;> decide
theorem prime_19 : Nat.Prime 19 := by norm_num
theorem prime_291271 : Nat.Prime 291271 := by
  apply lucas_primality 291271 15 (by reduce_mod_char)
  intro q hq hd
  rw [show 291271-1 = (2^1) * (3^1) * (5^1) * (7^1) * (19^1) * (73^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
    reduce_mod_char <;> decide
theorem prime_3495253 : Nat.Prime 3495253 := by
  apply lucas_primality 3495253 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 3495253-1 = (2^2) * (3^1) * (291271^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_291271 hd
    reduce_mod_char <;> decide
theorem prime_13981013 : Nat.Prime 13981013 := by
  apply lucas_primality 13981013 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 13981013-1 = (2^2) * (3495253^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3495253 hd
    reduce_mod_char <;> decide
theorem prime_27962027 : Nat.Prime 27962027 := by
  apply lucas_primality 27962027 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 27962027-1 = (2^1) * (13981013^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_13981013 hd
    reduce_mod_char <;> decide
theorem prime_7036874501652481 : Nat.Prime 7036874501652481 := by
  apply lucas_primality 7036874501652481 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 7036874501652481-1 = (2^24) * (3^1) * (5^1) * (27962027^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_27962027 hd
    reduce_mod_char <;> decide
theorem prime_14073749003304961 : Nat.Prime 14073749003304961 := by
  apply lucas_primality 14073749003304961 14 (by reduce_mod_char)
  intro q hq hd
  rw [show 14073749003304961-1 = (2^25) * (3^1) * (5^1) * (27962027^1) by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
    reduce_mod_char <;> decide
  · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq prime_27962027 hd
    reduce_mod_char <;> decide

end Erdos1052ExceptionalPrimes
