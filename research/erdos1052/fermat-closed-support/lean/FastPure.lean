import Pure
import Lookup

open scoped BigOperators

namespace FermatEnum

/-- The exact retained dyadic rows through exponent 96. The filter also retains 1. -/
def pureRows : List ℕ :=
  [1, 3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951, 618970019642690137449562111]

theorem purePool_zero : purePool 0 = pureRows.toFinset := by
  decide +kernel

theorem purePool_eq_list (lower : ℕ) :
    purePool lower = (pureRows.filter fun n => decide (lower ≤ n)).toFinset := by
  rw [List.toFinset_filter, ← purePool_zero]
  ext n
  simp [purePool, and_assoc, and_left_comm, and_comm]

/-- The table stores each threshold and the sum of all losses at or above it. -/
def pureSuffixData : List (ℕ × ℕ) :=
  [
    (1, 2609562861290391620646198520267336321912012800),
    (3, 1182315168584431739587912550817841185529266176),
    (7, 468691322231451799058769566093093617337892864),
    (31, 111879399054961828794198073730719833242206208),
    (127, 22676418260839336228055200640126387218284544),
    (8191, 375673062308713086519482367478025712304128),
    (131071, 27223918581672099932986769467895063773184),
    (524287, 5445847098732038271330794592261898240000),
    (2147483647, 1329227997022855916800873353606856704),
    (2305843009213693951, 1237940043897066293326512128),
    (618970019642690137449562111, 4611686018427387904)
  ]

private def suffixTable (units : ℕ → ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | n :: ns => (n, ((n :: ns).map units).sum) :: suffixTable units ns

theorem pureSuffixData_checked :
    pureSuffixData = suffixTable (lossUnits (2^150)) pureRows := by
  decide +kernel

/-- Compute the entire pure-bottom allowance with one ordered lookup. -/
def fastPureUnits (lower : ℕ) : ℕ :=
  ((pureSuffixData.find? fun row => decide (lower ≤ row.1)).map Prod.snd).getD 0

private theorem suffixLookup_eq (units : ℕ → ℕ) (lower : ℕ) (ns : List ℕ)
    (hs : ns.Pairwise (· ≤ ·)) :
    (((suffixTable units ns).find? fun row => decide (lower ≤ row.1)).map Prod.snd).getD 0
      = ((ns.filter fun n => decide (lower ≤ n)).map units).sum := by
  induction ns with
  | nil => simp [suffixTable]
  | cons n ns ih =>
    obtain ⟨hall, htail⟩ := List.pairwise_cons.mp hs
    by_cases hn : lower ≤ n
    · have hfilter : ns.filter (fun m => decide (lower ≤ m)) = ns :=
        List.filter_eq_self.mpr (fun m hm => decide_eq_true (hn.trans (hall m hm)))
      simp [suffixTable, hn, hfilter]
    · simpa [suffixTable, hn] using ih htail

theorem fastPureUnits_eq (lower : ℕ) :
    fastPureUnits lower = ∑ n ∈ purePool lower, lossUnits (2^150) n := by
  rw [fastPureUnits, pureSuffixData_checked, purePool_eq_list, List.sum_toFinset]
  · exact suffixLookup_eq _ _ _ (by decide +kernel)
  · exact List.Nodup.filter _ (by decide +kernel : pureRows.Nodup)

end FermatEnum
