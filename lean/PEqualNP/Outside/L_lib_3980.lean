import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3980_aux

theorem distinguish {α : Type*} (x : α) {S T : Finset α} (hs : x ∈ S) (ht : x ∉ T) : S ≠ T := by
  intro h
  exact ht (h ▸ hs)

end PEqualNP.Outside.L_lib_3980_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem PEqualNP.Outside.L_lib_3980 : (¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 5, 6, 9, 10, 13, 14, 17, 18, 19, 33, 34, 35, 49, 50, 77, 78, 92, 93, 94, 108, 109, 110, 113, 114, 117, 118, 121, 122, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel)) := by
  apply PEqualNP.Outside.L_lib_3980_aux.distinguish (fun _ => false)
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p 2 || p 3 || p 4 || p 5 || p 6 then 0 else 1, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel
