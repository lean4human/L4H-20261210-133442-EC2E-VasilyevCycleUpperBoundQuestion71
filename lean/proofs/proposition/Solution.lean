import Target
import Mathlib

open scoped Function


-- Bit x is set exactly when the witness takes an up step from x.
private def upMask : ℕ :=
  18609324048499690054620087914599804487069569042447287224980408555616565733503865596319948443854495544

private def movesUp (x : ℕ) : Bool := upMask.testBit x

private def witnessSet : Set ℕ := {x | x > 0 ∧ movesUp x = true}

private def step (x : ℕ) : ℕ :=
  if x > 0 && movesUp x then (3 * x + 1) / 2 else (x + 1) / 2

private theorem target_step : VasilyevQuestion71.T witnessSet = step := by
  funext x
  classical
  by_cases hx : 0 < x <;> cases hm : movesUp x <;>
    simp [VasilyevQuestion71.T, VasilyevQuestion71.U, VasilyevQuestion71.D,
      witnessSet, step, hx, hm]

private def upCount (x n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if (step^[i]) x > 0 && movesUp ((step^[i]) x) then 1 else 0

private structure Segment (x y n a : ℕ) : Prop where
  lands : (step^[n]) x = y
  noEarlierReturn : ∀ i : Fin n, 0 < i.val ∨ x ≠ 3 → (step^[i.val]) x ≠ 3
  moves : upCount x n = a

private theorem after_prefix {x y n : ℕ} (h : (step^[n]) x = y) (i : ℕ) :
    (step^[n + i]) x = (step^[i]) y := by
  rw [Nat.add_comm n i, Function.iterate_add_apply, h]

private theorem Segment.append {x y z n m a b : ℕ} (left : Segment x y n a)
    (right : Segment y z m b) (hmid : y ≠ 3) : Segment x z (n + m) (a + b) := by
  obtain ⟨hleft, hsafe, hcount⟩ := left
  obtain ⟨hright, hsuffix, hcount'⟩ := right
  refine ⟨(after_prefix hleft m).trans hright, ?_, ?_⟩
  · intro i hi
    by_cases hsmall : i.val < n
    · exact hsafe ⟨i.val, hsmall⟩ hi
    · let j := i.val - n
      have hj : j < m := by have := i.isLt; dsimp [j]; omega
      have hi' : i.val = n + j := by dsimp [j]; omega
      rw [hi', after_prefix hleft j]
      exact hsuffix ⟨j, hj⟩ (Or.inr hmid)
  · have hadd : upCount x (n + m) = upCount x n + upCount y m := by
      simp only [upCount, Finset.sum_range_add, after_prefix hleft]
    exact hadd.trans (congrArg₂ (· + ·) hcount hcount')

private theorem full_segment : Segment 3 3 195 122 := by
  -- Each record is (first vertex, next vertex, steps, up steps).
  have s1 : Segment 3 68 15 12 := ⟨by decide, by decide, by decide⟩
  have s2 : Segment 68 125 15 10 := ⟨by decide, by decide, by decide⟩
  have s3 : Segment 125 242 15 10 := ⟨by decide, by decide, by decide⟩
  have s4 : Segment 242 147 15 9 := ⟨by decide, by decide, by decide⟩
  have s5 : Segment 147 275 15 10 := ⟨by decide, by decide, by decide⟩
  have s6 : Segment 275 58 15 8 := ⟨by decide, by decide, by decide⟩
  have s7 : Segment 58 318 15 11 := ⟨by decide, by decide, by decide⟩
  have s8 : Segment 318 194 15 9 := ⟨by decide, by decide, by decide⟩
  have s9 : Segment 194 356 15 10 := ⟨by decide, by decide, by decide⟩
  have s10 : Segment 356 73 15 8 := ⟨by decide, by decide, by decide⟩
  have s11 : Segment 73 158 15 10 := ⟨by decide, by decide, by decide⟩
  have s12 : Segment 158 99 15 9 := ⟨by decide, by decide, by decide⟩
  have s13 : Segment 99 3 15 6 := ⟨by decide, by decide, by decide⟩
  have h1 : Segment 3 147 60 41 :=
    (s1.append s2 (by decide)).append (s3.append s4 (by decide)) (by decide)
  have h2 : Segment 147 194 60 38 :=
    (s5.append s6 (by decide)).append (s7.append s8 (by decide)) (by decide)
  have h3 : Segment 194 99 60 37 :=
    (s9.append s10 (by decide)).append (s11.append s12 (by decide)) (by decide)
  have first120 : Segment 3 194 120 79 := h1.append h2 (by decide)
  have first180 : Segment 3 99 180 116 := first120.append h3 (by decide)
  exact first180.append s13 (by decide)

private theorem count_up : VasilyevQuestion71.upCount witnessSet 3 195 = 122 := by
  classical
  unfold VasilyevQuestion71.upCount
  rw [target_step]
  calc
    _ = ∑ i ∈ Finset.range 195,
        (if (step^[i]) 3 ∈ witnessSet then 1 else (0 : ℕ)) := by
      exact (Finset.sum_boole (R := ℕ) (fun i => (step^[i]) 3 ∈ witnessSet) _).symm
    _ = upCount 3 195 := by
      apply Finset.sum_congr rfl
      intro i _
      have he : (step^[i]) 3 ∈ witnessSet ↔
          ((step^[i]) 3 > 0 && movesUp ((step^[i]) 3)) = true := by
        simp [witnessSet]
      exact if_congr he rfl rfl
    _ = 122 := full_segment.moves

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsub : witnessSet ⊆ VasilyevQuestion71.P := fun _ hx => hx.1
  have hperiod : ((VasilyevQuestion71.T witnessSet)^[195]) 3 = 3 := by
    rw [target_step]
    exact full_segment.lands
  have hleast (k : ℕ) (hk : 0 < k) (hlt : k < 195) :
      ((VasilyevQuestion71.T witnessSet)^[k]) 3 ≠ 3 := by
    rw [target_step]
    exact full_segment.noEarlierReturn ⟨k, hlt⟩ (Or.inl hk)
  have hbound := h witnessSet hsub 3 195 (by decide) (by decide) hperiod hleast
  rw [count_up] at hbound
  exact (by decide : ¬ (2 : ℕ) ^ 195 < 3 ^ (122 + 1)) hbound
