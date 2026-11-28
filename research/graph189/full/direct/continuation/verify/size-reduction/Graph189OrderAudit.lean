import Graph189MatchedFloor

namespace Graph189OrderAudit

def possible (k e : ℕ) : Bool :=
  let b := 5*k-4
  let w := Graph189RootWidth.width b k (k+e)
  let L := b-(k+e)-k-2
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  decide (Graph189MatchedFloor.Fits b k e ∧ (w-k)*L≤k*(2*k-e-1) ∧
    (m+t≤w+1 → 2*k+(k+1)*(t-1)<b → (k*w+m*t)*L≤k*(k*(k+e))))

example : possible 22 3 = true := by decide

end Graph189OrderAudit
