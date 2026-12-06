import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2760

open Classical

theorem kl {ι : Type} [Fintype ι] : ∀ (r : ℕ) (A : ι → Fin r → ℤ),
    ∃ (Bm : ι → Fin r → ℤ) (Em : Fin r → ι → ℤ),
      ∀ x c, ∑ b, Bm x b * ∑ y, Em b y * A y c = A x c := by
  intro r
  induction r with
  | zero =>
    intro A
    exact ⟨fun _ b => b.elim0, fun b => b.elim0, fun x c => c.elim0⟩
  | succ r ih =>
    intro A
    obtain ⟨h, hI⟩ :=
      (IsPrincipalIdealRing.principal (Ideal.span (Set.range fun x => A x 0))).principal
    have hdiv : ∀ x, ∃ c, c * h = A x 0 := by
      intro x
      have hx : A x 0 ∈ Ideal.span (Set.range fun x => A x 0) := Ideal.subset_span ⟨x, rfl⟩
      rw [hI] at hx
      exact Ideal.mem_span_singleton'.mp hx
    choose bv hbv using hdiv
    have hh : h ∈ Ideal.span (Set.range fun x => A x 0) := by
      rw [hI]
      exact Submodule.mem_span_singleton_self h
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hh
    have he' : ∑ y, e y * A y 0 = h := he
    obtain ⟨Bm', Em', hBE⟩ := ih (fun x c => A x c.succ - bv x * ∑ y, e y * A y c.succ)
    refine ⟨fun x => Fin.cons (bv x) (Bm' x),
      Fin.cons e (fun b y => Em' b y - (∑ z, Em' b z * bv z) * e y), ?_⟩
    intro x c
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have key : ∀ (b : Fin r) (c : Fin (r + 1)),
        ∑ y, (Em' b y - (∑ z, Em' b z * bv z) * e y) * A y c
        = ∑ y, Em' b y * A y c - (∑ z, Em' b z * bv z) * ∑ y, e y * A y c := by
      intro b c
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    refine Fin.cases ?_ ?_ c
    · have h0 : ∀ b : Fin r, ∑ y, (Em' b y - (∑ z, Em' b z * bv z) * e y) * A y 0 = 0 := by
        intro b
        rw [key, he']
        have h2 : ∑ y, Em' b y * A y 0 = (∑ z, Em' b z * bv z) * h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          rw [← hbv y]
          ring
        rw [h2]
        ring
      simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
      rw [he', hbv]
    · intro c'
      have h1 : ∀ b : Fin r, ∑ y, (Em' b y - (∑ z, Em' b z * bv z) * e y) * A y c'.succ
          = ∑ y, Em' b y * (A y c'.succ - bv y * ∑ w, e w * A w c'.succ) := by
        intro b
        rw [key]
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring
      simp only [h1]
      rw [hBE x c']
      ring

def below {ι : Type} {t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : ι → Fin (t + 1))
    (e : Fin (t + 1)) (j : ι) : Prop :=
  ∃ m : ℕ, par^[m] (home j) = e

noncomputable def mix {ι : Type} {t : ℕ} (par : Fin (t + 1) → Fin (t + 1))
    (home : ι → Fin (t + 1)) (e : Fin (t + 1)) (X Y : ι → ℕ) : ι → ℕ :=
  fun j => if below par home e j then X j else Y j

theorem mix_self {ι : Type} {t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : ι → Fin (t + 1))
    (e : Fin (t + 1)) (X : ι → ℕ) : mix par home e X X = X := by
  funext j
  simp [mix]

theorem sumA {R : Type} [CommRing R] {Q β : Type} [Fintype Q] [Fintype β]
    (A : Q → R) (B : Q → β → R) (G : β → R) :
    ∑ q, A q * ∑ b, B q b * G b = ∑ b, (∑ q, A q * B q b) * G b := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

theorem sumB {R : Type} [CommRing R] {Q3 β Q : Type} [Fintype Q3] [Fintype β] [Fintype Q]
    (A : Q3 → R) (B : β → R) (E : β → Q → R) (f : Q3 → Q → R) :
    ∑ q3, A q3 * ∑ b, B b * ∑ q, E b q * f q3 q =
      ∑ b, B b * ∑ q, E b q * ∑ q3, A q3 * f q3 q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun q3 _ => ?_))
  ring

theorem sumI {R : Type} [CommRing R] {r : ℕ} (hr : 0 < r) :
    ∑ b : Fin r, (if b.val = 0 then (1 : R) else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
  · simp
  · intro b _ hb
    have h1 : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem tree_thm (R : Type) [CommRing R] : ∀ (t : ℕ) (ι Q : Type) [Fintype Q]
    (par : Fin (t + 1) → Fin (t + 1)) (home : ι → Fin (t + 1)) (slots : Fin (t + 1) → ℕ)
    (F : (ι → ℕ) → R) (conf : Q → ι → ℕ)
    (Bf : (e : Fin (t + 1)) → (ι → ℕ) → Fin (slots e) → R)
    (Ef : (e : Fin (t + 1)) → Fin (slots e) → Q → R),
    par 0 = 0 → (∀ i, i ≠ 0 → par i < i) → slots 0 = 1 → (∀ i, 0 < slots i) →
    (∀ e, e ≠ 0 → ∀ X Y, F (mix par home e X Y) =
      ∑ b, Bf e X b * ∑ q, Ef e b q * F (mix par home e (conf q) Y)) →
    (∀ e X X', (∀ j, below par home e j → X j = X' j) → Bf e X = Bf e X') →
    ∃ T : Fin (t + 1) → (ι → ℕ) → ((i : Fin (t + 1)) → Fin (slots i)) → R,
      (∀ i X Y s v, (∀ j, home j = i → X j = Y j) →
        (∀ e, e ≠ 0 → (i = e ∨ par e = i) → s e = v e) → T i X s = T i Y v) ∧
      ∀ Z, F Z = ∑ s : ((i : Fin (t + 1)) → Fin (slots i)), ∏ i, T i Z s := by
  intro t
  induction t with
  | zero =>
    intro ι Q _ par home slots F conf Bf Ef hpar0 hpar h0 hpos H1 H2
    refine ⟨fun _ Z _ => F Z, ?_, ?_⟩
    · intro i X Y s v hXY _
      have hEq : X = Y := by
        funext j
        apply hXY j
        apply Fin.ext
        have h1 := (home j).isLt
        have h2 := i.isLt
        omega
      rw [hEq]
    · intro Z
      have hcard : Fintype.card ((i : Fin (0 + 1)) → Fin (slots i)) = 1 := by
        rw [Fintype.card_pi]
        simp [h0]
      rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
      simp
  | succ t ih =>
    intro ι Q _ par home slots F conf Bf Ef hpar0 hpar h0 hpos H1 H2
    have hl0 : Fin.last (t + 1) ≠ 0 := by
      intro h
      have h' := congrArg Fin.val h
      simp at h'
    have hle : ∀ x : Fin (t + 1 + 1), par x ≤ x := by
      intro x
      by_cases hx : x = 0
      · rw [hx, hpar0]
      · exact (hpar x hx).le
    have hiterle : ∀ (m : ℕ) (x : Fin (t + 1 + 1)), par^[m] x ≤ x := by
      intro m
      induction m with
      | zero =>
        intro x
        exact le_refl _
      | succ m ihm =>
        intro x
        rw [Function.iterate_succ_apply]
        exact (ihm (par x)).trans (hle x)
    obtain ⟨par', hcs⟩ : ∃ par' : Fin (t + 1) → Fin (t + 1),
        ∀ i, Fin.castSucc (par' i) = par (Fin.castSucc i) := by
      have hlt : ∀ i : Fin (t + 1), (par (Fin.castSucc i)).val < t + 1 := by
        intro i
        have h1 := Fin.le_def.mp (hle (Fin.castSucc i))
        have h2 : (Fin.castSucc i).val < t + 1 := by
          rw [Fin.val_castSucc]
          exact i.isLt
        omega
      exact ⟨fun i => Fin.castLT (par (Fin.castSucc i)) (hlt i), fun i => Fin.castSucc_castLT _ _⟩
    obtain ⟨p', hp'⟩ : ∃ p' : Fin (t + 1), Fin.castSucc p' = par (Fin.last (t + 1)) := by
      have h1 := Fin.lt_def.mp (hpar _ hl0)
      rw [Fin.val_last] at h1
      exact ⟨Fin.castLT (par (Fin.last (t + 1))) h1, Fin.castSucc_castLT _ _⟩
    have hiter : ∀ (m : ℕ) (x : Fin (t + 1)),
        Fin.castSucc (par'^[m] x) = par^[m] (Fin.castSucc x) := by
      intro m
      induction m with
      | zero =>
        intro x
        rfl
      | succ m ihm =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ihm, hcs]
    obtain ⟨home', hh0, hh1, hh2⟩ : ∃ home' : Option ι → Fin (t + 1), home' none = p' ∧
        (∀ j, home j = Fin.last (t + 1) → home' (some j) = p') ∧
        (∀ j, home j ≠ Fin.last (t + 1) → Fin.castSucc (home' (some j)) = home j) := by
      refine ⟨fun o => match o with
        | none => p'
        | some j => if h : home j = Fin.last (t + 1) then p' else Fin.castPred (home j) h,
        rfl, ?_, ?_⟩
      · intro j hj
        simp [hj]
      · intro j hj
        simp [hj]
    have hleaf : ∀ j, below par home (Fin.last (t + 1)) j ↔ home j = Fin.last (t + 1) := by
      intro j
      constructor
      · rintro ⟨m, hm⟩
        have h1 := hiterle m (home j)
        rw [hm] at h1
        exact le_antisymm (Fin.le_last _) h1
      · intro h
        exact ⟨0, h⟩
    obtain ⟨anc, hanc⟩ : ∃ anc : Fin (t + 1) → Prop, ∀ e', anc e' ↔ ∃ m : ℕ, par'^[m] p' = e' :=
      ⟨_, fun _ => Iff.rfl⟩
    have hB2 : ∀ e', below par' home' e' none ↔ anc e' := by
      intro e'
      rw [hanc]
      unfold below
      rw [hh0]
    have hA1 : ∀ e', anc e' → ∀ j, home j = Fin.last (t + 1) →
        below par home (Fin.castSucc e') j := by
      intro e' ha j hj
      obtain ⟨m, hm⟩ := (hanc e').mp ha
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hj, ← hp', ← hiter, hm]
    have hA2 : ∀ e', ¬ anc e' → ∀ j, home j = Fin.last (t + 1) →
        ¬ below par home (Fin.castSucc e') j := by
      intro e' ha j hj hb
      obtain ⟨m, hm⟩ := hb
      cases m with
      | zero =>
        have h1 : home j = Fin.castSucc e' := hm
        rw [hj] at h1
        exact (Fin.castSucc_lt_last e').ne h1.symm
      | succ m =>
        rw [Function.iterate_succ_apply, hj, ← hp', ← hiter] at hm
        exact ha ((hanc e').mpr ⟨m, Fin.castSucc_injective _ hm⟩)
    have hB1 : ∀ e' j, below par' home' e' (some j) ↔ below par home (Fin.castSucc e') j := by
      intro e' j
      by_cases hj : home j = Fin.last (t + 1)
      · constructor
        · rintro ⟨m, hm⟩
          rw [hh1 j hj] at hm
          exact hA1 e' ((hanc e').mpr ⟨m, hm⟩) j hj
        · intro hb
          by_contra hno
          have hna : ¬ anc e' := by
            intro ha
            obtain ⟨m, hm⟩ := (hanc e').mp ha
            apply hno
            refine ⟨m, ?_⟩
            rw [hh1 j hj]
            exact hm
          exact hA2 e' hna j hj hb
      · constructor
        · rintro ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [← hh2 j hj, ← hiter, hm]
        · rintro ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [← hh2 j hj, ← hiter] at hm
          exact Fin.castSucc_injective _ hm
    have hM1 : ∀ e' (X' Y' : Option ι → ℕ), (fun j => mix par' home' e' X' Y' (some j)) =
        mix par home (Fin.castSucc e') (fun j => X' (some j)) (fun j => Y' (some j)) := by
      intro e' X' Y'
      funext j
      unfold mix
      by_cases h : below par home (Fin.castSucc e') j
      · rw [if_pos h, if_pos ((hB1 e' j).mpr h)]
      · rw [if_neg h, if_neg (fun h' => h ((hB1 e' j).mp h'))]
    have hM2a : ∀ e' (X' Y' : Option ι → ℕ), anc e' → mix par' home' e' X' Y' none = X' none := by
      intro e' X' Y' ha
      unfold mix
      rw [if_pos ((hB2 e').mpr ha)]
    have hM2n : ∀ e' (X' Y' : Option ι → ℕ), ¬ anc e' →
        mix par' home' e' X' Y' none = Y' none := by
      intro e' X' Y' ha
      unfold mix
      rw [if_neg (fun h => ha ((hB2 e').mp h))]
    
    have hne : ∀ e' : Fin (t + 1), e' ≠ 0 → Fin.castSucc e' ≠ 0 := by
      intro e' he' h
      apply he'
      apply Fin.ext
      have h2 := congrArg Fin.val h
      simpa using h2
    have hMa : ∀ e', anc e' → ∀ c X Y : ι → ℕ,
        mix par home (Fin.last (t + 1)) c (mix par home (Fin.castSucc e') X Y) =
        mix par home (Fin.castSucc e') (mix par home (Fin.last (t + 1)) c X) Y := by
      intro e' ha c X Y
      funext j
      simp only [mix]
      by_cases hl : below par home (Fin.last (t + 1)) j
      · have he : below par home (Fin.castSucc e') j := hA1 e' ha j ((hleaf j).mp hl)
        simp [hl, he]
      · simp [hl]
    have hMn : ∀ e', ¬ anc e' → ∀ c X Y : ι → ℕ,
        mix par home (Fin.last (t + 1)) c (mix par home (Fin.castSucc e') X Y) =
        mix par home (Fin.castSucc e') X (mix par home (Fin.last (t + 1)) c Y) := by
      intro e' ha c X Y
      funext j
      simp only [mix]
      by_cases hl : below par home (Fin.last (t + 1)) j
      · have he : ¬ below par home (Fin.castSucc e') j := hA2 e' ha j ((hleaf j).mp hl)
        simp [hl, he]
      · simp [hl]
    obtain ⟨φ, hφ⟩ : ∃ φ : Fin (slots (Fin.last (t + 1))) → (ι → ℕ) → R, ∀ a Y,
        φ a Y = ∑ q, Ef (Fin.last (t + 1)) a q *
          F (mix par home (Fin.last (t + 1)) (conf q) Y) :=
      ⟨_, fun _ _ => rfl⟩
    have hK0 : ∀ W, F W = ∑ b, Bf (Fin.last (t + 1)) W b * φ b W := by
      intro W
      have h := H1 _ hl0 W W
      rw [mix_self] at h
      rw [h]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hφ]
    obtain ⟨Φ, hΦp, hΦn⟩ : ∃ Φ : ℕ → (ι → ℕ) → R,
        (∀ (b : Fin (slots (Fin.last (t + 1)))) Y, Φ b.val Y = φ b Y) ∧
        (∀ n Y, ¬ n < slots (Fin.last (t + 1)) → Φ n Y = 0) := by
      refine ⟨fun n Y => if h : n < slots (Fin.last (t + 1)) then φ ⟨n, h⟩ Y else 0, ?_, ?_⟩
      · intro b Y
        simp
      · intro n Y hn
        simp [hn]
    obtain ⟨K, hKp, hKn⟩ : ∃ K : (e' : Fin (t + 1)) → ℕ → (ι → ℕ) →
          Fin (slots (Fin.castSucc e')) → R,
        (∀ e' (a : Fin (slots (Fin.last (t + 1)))) Xs β, K e' a.val Xs β =
          ∑ q, Ef (Fin.last (t + 1)) a q *
            Bf (Fin.castSucc e') (mix par home (Fin.last (t + 1)) (conf q) Xs) β) ∧
        (∀ e' n Xs β, ¬ n < slots (Fin.last (t + 1)) → K e' n Xs β = 0) := by
      refine ⟨fun e' n Xs β => if h : n < slots (Fin.last (t + 1)) then
        ∑ q, Ef (Fin.last (t + 1)) ⟨n, h⟩ q *
          Bf (Fin.castSucc e') (mix par home (Fin.last (t + 1)) (conf q) Xs) β else 0, ?_, ?_⟩
      · intro e' a Xs β
        simp
      · intro e' n Xs β hn
        simp [hn]
    have hKlin : ∀ e', anc e' → e' ≠ 0 → ∀ n (Xs Ys : ι → ℕ),
        Φ n (mix par home (Fin.castSucc e') Xs Ys) =
        ∑ β, K e' n Xs β * ∑ q, Ef (Fin.castSucc e') β q *
          F (mix par home (Fin.castSucc e') (conf q) Ys) := by
      intro e' ha he' n Xs Ys
      by_cases h : n < slots (Fin.last (t + 1))
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (slots (Fin.last (t + 1))), a.val = n := ⟨⟨n, h⟩, rfl⟩
        have h1 : ∀ q, F (mix par home (Fin.last (t + 1)) (conf q)
            (mix par home (Fin.castSucc e') Xs Ys)) =
            ∑ β, Bf (Fin.castSucc e') (mix par home (Fin.last (t + 1)) (conf q) Xs) β *
              ∑ q2, Ef (Fin.castSucc e') β q2 *
                F (mix par home (Fin.castSucc e') (conf q2) Ys) := by
          intro q
          rw [hMa e' ha, H1 _ (hne e' he')]
        rw [hΦp, hφ]
        simp only [h1, hKp]
        exact sumA _ _ _
      · have hz : ∀ Xs β, K e' n Xs β = 0 := fun Xs β => hKn e' n Xs β h
        rw [hΦn _ _ h]
        simp [hz]
    have hΦlin : ∀ e', ¬ anc e' → e' ≠ 0 → ∀ n (Xs Ys : ι → ℕ),
        Φ n (mix par home (Fin.castSucc e') Xs Ys) =
        ∑ β, Bf (Fin.castSucc e') Xs β * ∑ q, Ef (Fin.castSucc e') β q *
          Φ n (mix par home (Fin.castSucc e') (conf q) Ys) := by
      intro e' ha he' n Xs Ys
      by_cases h : n < slots (Fin.last (t + 1))
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (slots (Fin.last (t + 1))), a.val = n := ⟨⟨n, h⟩, rfl⟩
        have h1 : ∀ q3, F (mix par home (Fin.last (t + 1)) (conf q3)
            (mix par home (Fin.castSucc e') Xs Ys)) =
            ∑ β, Bf (Fin.castSucc e') Xs β * ∑ q, Ef (Fin.castSucc e') β q *
              F (mix par home (Fin.last (t + 1)) (conf q3)
                (mix par home (Fin.castSucc e') (conf q) Ys)) := by
          intro q3
          rw [hMn e' ha, H1 _ (hne e' he')]
          refine Finset.sum_congr rfl (fun β _ => ?_)
          congr 1
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [hMn e' ha]
        simp only [hΦp, hφ, h1]
        exact sumB _ _ _ _
      · have hz : ∀ Y, Φ n Y = 0 := fun Y => hΦn n Y h
        simp [hz]
    have hBl : ∀ e', anc e' → ∀ c Ys : ι → ℕ,
        Bf (Fin.last (t + 1)) (mix par home (Fin.castSucc e') c Ys) =
        Bf (Fin.last (t + 1)) c := by
      intro e' ha c Ys
      apply H2
      intro j hj
      simp only [mix]
      rw [if_pos (hA1 e' ha j ((hleaf j).mp hj))]
    have hKcongr : ∀ e' n (Xs Xs2 : ι → ℕ) β,
        (∀ j, below par home (Fin.castSucc e') j → Xs j = Xs2 j) →
        K e' n Xs β = K e' n Xs2 β := by
      intro e' n Xs Xs2 β hX
      by_cases h : n < slots (Fin.last (t + 1))
      · obtain ⟨a, rfl⟩ : ∃ a : Fin (slots (Fin.last (t + 1))), a.val = n := ⟨⟨n, h⟩, rfl⟩
        rw [hKp, hKp]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have h2 : Bf (Fin.castSucc e') (mix par home (Fin.last (t + 1)) (conf q) Xs) =
            Bf (Fin.castSucc e') (mix par home (Fin.last (t + 1)) (conf q) Xs2) := by
          apply H2
          intro j hj
          simp only [mix]
          rw [hX j hj]
        rw [h2]
      · rw [hKn _ _ _ _ h, hKn _ _ _ _ h]
    obtain ⟨conf', hc0, hc1⟩ : ∃ conf' : Q × Fin (slots (Fin.last (t + 1))) → Option ι → ℕ,
        (∀ qb, conf' qb none = qb.2.val) ∧ (∀ qb j, conf' qb (some j) = conf qb.1 j) :=
      ⟨fun qb o => match o with
        | none => qb.2.val
        | some j => conf qb.1 j, fun _ => rfl, fun _ _ => rfl⟩
    have hcf : ∀ qb : Q × Fin (slots (Fin.last (t + 1))),
        (fun j => conf' qb (some j)) = conf qb.1 := by
      intro qb
      funext j
      exact hc1 qb j
    have H1' : ∀ e' : Fin (t + 1), e' ≠ 0 → ∀ X' Y' : Option ι → ℕ,
        Φ (mix par' home' e' X' Y' none) (fun j => mix par' home' e' X' Y' (some j)) =
        ∑ β, (if anc e' then K e' (X' none) (fun j => X' (some j)) β
            else Bf (Fin.castSucc e') (fun j => X' (some j)) β) *
          ∑ qb : Q × Fin (slots (Fin.last (t + 1))),
            (if anc e' then
                Ef (Fin.castSucc e') β qb.1 * Bf (Fin.last (t + 1)) (conf qb.1) qb.2
              else Ef (Fin.castSucc e') β qb.1 * (if qb.2.val = 0 then 1 else 0)) *
            Φ (mix par' home' e' (conf' qb) Y' none)
              (fun j => mix par' home' e' (conf' qb) Y' (some j)) := by
      intro e' he' X' Y'
      by_cases ha : anc e'
      · have hma : ∀ X' Y' : Option ι → ℕ, mix par' home' e' X' Y' none = X' none :=
          fun X' Y' => hM2a e' X' Y' ha
        simp only [ha, ↓reduceIte, hM1, hma, hc0, hcf, hΦp]
        rw [hKlin e' ha he' (X' none) (fun j => X' (some j)) (fun j => Y' (some j))]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        dsimp only
        rw [hK0 (mix par home (Fin.castSucc e') (conf q) (fun j => Y' (some j))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [hBl e' ha]
        ring
      · have hmn : ∀ X' Y' : Option ι → ℕ, mix par' home' e' X' Y' none = Y' none :=
          fun X' Y' => hM2n e' X' Y' ha
        simp only [ha, ↓reduceIte, hM1, hmn, hcf]
        rw [hΦlin e' ha he' (Y' none) (fun j => X' (some j)) (fun j => Y' (some j))]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        dsimp only
        rw [← Finset.sum_mul, ← Finset.mul_sum, sumI (hpos _), mul_one]
    have H2' : ∀ (e' : Fin (t + 1)) (X' X2 : Option ι → ℕ),
        (∀ o, below par' home' e' o → X' o = X2 o) →
        (fun β => if anc e' then K e' (X' none) (fun j => X' (some j)) β
            else Bf (Fin.castSucc e') (fun j => X' (some j)) β) =
        (fun β => if anc e' then K e' (X2 none) (fun j => X2 (some j)) β
            else Bf (Fin.castSucc e') (fun j => X2 (some j)) β) := by
      intro e' X' X2 h
      funext β
      have hs : ∀ j, below par home (Fin.castSucc e') j → X' (some j) = X2 (some j) :=
        fun j hj => h (some j) ((hB1 e' j).mpr hj)
      by_cases ha : anc e'
      · simp only [ha, ↓reduceIte]
        rw [h none ((hB2 e').mpr ha)]
        exact hKcongr e' _ _ _ β hs
      · simp only [ha, ↓reduceIte]
        exact congrFun (H2 _ _ _ hs) β
    have hcz : Fin.castSucc (0 : Fin (t + 1)) = 0 := by simp
    have hpar0' : par' 0 = 0 := by
      apply Fin.castSucc_injective
      rw [hcs, hcz, hpar0]
    have hpar' : ∀ i, i ≠ 0 → par' i < i := by
      intro i hi
      rw [← Fin.castSucc_lt_castSucc_iff, hcs]
      exact hpar _ (hne i hi)
    have h0' : slots (Fin.castSucc (0 : Fin (t + 1))) = 1 := by
      rw [hcz]
      exact h0
    obtain ⟨T', hT'loc, hT'sum⟩ := ih (Option ι) (Q × Fin (slots (Fin.last (t + 1)))) par' home'
      (fun i => slots (Fin.castSucc i))
      (fun x' => Φ (x' none) (fun j => x' (some j)))
      conf'
      (fun e' X' β => if anc e' then K e' (X' none) (fun j => X' (some j)) β
        else Bf (Fin.castSucc e') (fun j => X' (some j)) β)
      (fun e' β qb => if anc e' then
          Ef (Fin.castSucc e') β qb.1 * Bf (Fin.last (t + 1)) (conf qb.1) qb.2
        else Ef (Fin.castSucc e') β qb.1 * (if qb.2.val = 0 then 1 else 0))
      hpar0' hpar' h0' (fun i => hpos _) H1' H2'
    obtain ⟨ext, hext0, hext1, hext2⟩ : ∃ ext : (ι → ℕ) → Fin (slots (Fin.last (t + 1))) →
          Option ι → ℕ,
        (∀ Z b, ext Z b none = b.val) ∧
        (∀ Z b j, home j = Fin.last (t + 1) → ext Z b (some j) = 0) ∧
        (∀ Z b j, home j ≠ Fin.last (t + 1) → ext Z b (some j) = Z j) := by
      refine ⟨fun Z b o => match o with
        | none => b.val
        | some j => if home j = Fin.last (t + 1) then 0 else Z j, fun _ _ => rfl, ?_, ?_⟩
      · intro Z b j hj
        simp [hj]
      · intro Z b j hj
        simp [hj]
    refine ⟨fun i Z s => Fin.lastCases (motive := fun _ => R)
        (Bf (Fin.last (t + 1)) Z (s (Fin.last (t + 1))))
        (fun i' => T' i' (ext Z (s (Fin.last (t + 1)))) (fun e' => s (Fin.castSucc e'))) i,
      ?_, ?_⟩
    · intro i X Y s v hXY hsv
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · simp only [Fin.lastCases_castSucc]
        apply hT'loc
        · intro o ho
          cases o with
          | none =>
            rw [hh0] at ho
            have h2 : s (Fin.last (t + 1)) = v (Fin.last (t + 1)) := by
              apply hsv _ hl0
              right
              rw [← hp', ho]
            rw [hext0, hext0, h2]
          | some j =>
            by_cases hj : home j = Fin.last (t + 1)
            · rw [hext1 _ _ _ hj, hext1 _ _ _ hj]
            · rw [hext2 _ _ _ hj, hext2 _ _ _ hj]
              apply hXY
              rw [← hh2 j hj, ho]
        · intro e' he' hor
          apply hsv _ (hne e' he')
          rcases hor with h | h
          · left
            rw [h]
          · right
            rw [← hcs, h]
      · simp only [Fin.lastCases_last]
        have h1 : Bf (Fin.last (t + 1)) X = Bf (Fin.last (t + 1)) Y :=
          H2 _ X Y (fun j hj => hXY j ((hleaf j).mp hj))
        have h2 : s (Fin.last (t + 1)) = v (Fin.last (t + 1)) := hsv _ hl0 (Or.inl rfl)
        rw [h1, h2]
    · intro Z
      have hprod : ∀ s : ((i : Fin (t + 1 + 1)) → Fin (slots i)),
          ∏ i, (Fin.lastCases (motive := fun _ => R)
            (Bf (Fin.last (t + 1)) Z (s (Fin.last (t + 1))))
            (fun i' => T' i' (ext Z (s (Fin.last (t + 1)))) (fun e' => s (Fin.castSucc e'))) i) =
          (∏ i', T' i' (ext Z (s (Fin.last (t + 1)))) (fun e' => s (Fin.castSucc e'))) *
            Bf (Fin.last (t + 1)) Z (s (Fin.last (t + 1))) := by
        intro s
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      simp only [hprod]
      rw [← (Fin.snocEquiv (fun i => Fin (slots i))).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hK0 Z]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hφeq : φ b (fun j => ext Z b (some j)) = φ b Z := by
        rw [hφ, hφ]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have hm : mix par home (Fin.last (t + 1)) (conf q) (fun j => ext Z b (some j)) =
            mix par home (Fin.last (t + 1)) (conf q) Z := by
          funext j
          simp only [mix]
          by_cases hj : home j = Fin.last (t + 1)
          · rw [if_pos ((hleaf j).mpr hj), if_pos ((hleaf j).mpr hj)]
          · rw [if_neg (fun h => hj ((hleaf j).mp h)), if_neg (fun h => hj ((hleaf j).mp h)),
              hext2 Z b j hj]
        rw [hm]
      rw [← Finset.sum_mul, ← hT'sum, hext0, hΦp, hφeq, mul_comm]

noncomputable def supp {k : ℕ} (x : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j => x j ≠ 0)

noncomputable def ind {k : ℕ} (X : Finset (Fin k)) : Fin k → ℕ :=
  fun j => if j ∈ X then 1 else 0

theorem mem_supp {k : ℕ} (x : Fin k → ℕ) (j : Fin k) : j ∈ supp x ↔ x j ≠ 0 := by
  simp [supp]

theorem supp_ind {k : ℕ} (X : Finset (Fin k)) : supp (ind X) = X := by
  ext j
  simp [supp, ind]

theorem supp_mix {k t : ℕ} (par : Fin (t + 1) → Fin (t + 1)) (home : Fin k → Fin (t + 1))
    (e : Fin (t + 1)) (bel : Finset (Fin k))
    (hbel : ∀ j, j ∈ bel ↔ ∃ m : ℕ, par^[m] (home j) = e)
    (X Y : Fin k → ℕ) (X0 : Finset (Fin k)) (hX0 : ∀ j, j ∈ bel → (j ∈ X0 ↔ X j ≠ 0))
    (j : Fin k) :
    j ∈ supp (mix par home e X Y) ↔ (j ∈ X0 ∧ j ∈ bel) ∨ (j ∈ supp Y ∧ j ∉ bel) := by
  simp only [mem_supp, mix]
  by_cases hb : j ∈ bel
  · have hb' : below par home e j := (hbel j).mp hb
    simp [hb, hb', hX0 j hb]
  · have hb' : ¬ below par home e j := fun h => hb ((hbel j).mpr h)
    simp [hb, hb']

theorem fwd (k t M : ℕ) (hM : 2 ≤ M) (par : Fin (t + 1) → Fin (t + 1))
    (home : Fin k → Fin (t + 1))
    (F : Finset (Fin k) → ℕ) (hpar0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (bel : Fin (t + 1) → Finset (Fin k))
    (hbel : ∀ i j, j ∈ bel i ↔ ∃ m : ℕ, par^[m] (home j) = i)
    (entry : Fin (t + 1) → Finset (Fin k) → Finset (Fin k) → ℕ)
    (hentry : ∀ i X Y Z, (∀ j, j ∈ Z ↔ (j ∈ X ∧ j ∈ bel i) ∨ (j ∈ Y ∧ j ∉ bel i)) →
      entry i X Y = F Z)
    (slots : Fin (t + 1) → ℕ) (h0 : slots 0 = 1) (hpos : ∀ i, 0 < slots i)
    [instS : Fintype ((i : Fin (t + 1)) → Fin (slots i))]
    (hyp : ∀ i, i ≠ 0 → ∃ A C : Fin (slots i) → Finset (Fin k) → ℕ,
      ∀ X Y, entry i X Y % M = (∑ b, A b X * C b Y) % M) :
    ∃ T : Fin (t + 1) → Finset (Fin k) → ((i : Fin (t + 1)) → Fin (slots i)) → ℕ,
      (∀ i X s, T i X s < M) ∧
      (∀ i X Y s v, (∀ j, home j = i → (j ∈ X ↔ j ∈ Y)) →
        (∀ e, e ≠ 0 → (i = e ∨ par e = i) → s e = v e) → T i X s = T i Y v) ∧
      ∀ X, F X % M = (∑ s, ∏ i, T i X s) % M := by
  obtain rfl : instS = Pi.instFintype := Subsingleton.elim _ _
  have hNZ : NeZero M := ⟨by omega⟩
  have hfr : ∀ e : Fin (t + 1), ∃ (Bm : Finset (Fin k) → Fin (slots e) → ZMod M)
      (Em : Fin (slots e) → Finset (Fin k) → ZMod M), e ≠ 0 → ∀ X Y,
      (entry e X Y : ZMod M) = ∑ b, Bm X b * ∑ X', Em b X' * (entry e X' Y : ZMod M) := by
    intro e
    by_cases he : e = 0
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h => absurd he h⟩
    · obtain ⟨A, C, hAC⟩ := hyp e he
      obtain ⟨Bm, Em, hBE⟩ := kl (slots e) (fun (X : Finset (Fin k)) b => (A b X : ℤ))
      refine ⟨fun X b => (Bm X b : ZMod M), fun b X => (Em b X : ZMod M), fun _ X Y => ?_⟩
      have hcast : ∀ X Y, (entry e X Y : ZMod M) =
          ∑ c, (A c X : ZMod M) * (C c Y : ZMod M) := by
        intro X Y
        have h := (ZMod.natCast_eq_natCast_iff' _ _ M).mpr (hAC X Y)
        rw [h, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Nat.cast_mul]
      have hBE' : ∀ X c, ∑ b, (Bm X b : ZMod M) *
          ∑ X', (Em b X' : ZMod M) * (A c X' : ZMod M) = (A c X : ZMod M) := by
        intro X c
        have h : ((∑ b, Bm X b * ∑ y, Em b y * (A c y : ℤ) : ℤ) : ZMod M) =
            ((A c X : ℤ) : ZMod M) := by
          rw [hBE X c]
        push_cast at h
        exact h
      simp only [hcast]
      calc ∑ c, (A c X : ZMod M) * (C c Y : ZMod M)
          = ∑ c, (∑ b, (Bm X b : ZMod M) *
              ∑ X', (Em b X' : ZMod M) * (A c X' : ZMod M)) * (C c Y : ZMod M) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [hBE']
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun X' _ => Finset.sum_congr rfl (fun c _ => ?_))
            ring
  choose Bm Em hBE using hfr
  have H1 : ∀ e, e ≠ 0 → ∀ X Y : Fin k → ℕ,
      (F (supp (mix par home e X Y)) : ZMod M) =
      ∑ b, Bm e ((supp X).filter (fun j => j ∈ bel e)) b *
        ∑ q, Em e b q * (F (supp (mix par home e (ind q) Y)) : ZMod M) := by
    intro e he X Y
    have h := hBE e he ((supp X).filter (fun j => j ∈ bel e)) (supp Y)
    have e1 : entry e ((supp X).filter (fun j => j ∈ bel e)) (supp Y) =
        F (supp (mix par home e X Y)) :=
      hentry e _ _ _ (fun j => supp_mix par home e (bel e) (hbel e) X Y _
        (by intro j hj; simp [mem_supp, hj]) j)
    have e2 : ∀ q, entry e q (supp Y) = F (supp (mix par home e (ind q) Y)) := fun q =>
      hentry e _ _ _ (fun j => supp_mix par home e (bel e) (hbel e) (ind q) Y q
        (by intro j _; simp [ind]) j)
    rw [e1] at h
    simp only [e2] at h
    exact h
  have H2 : ∀ e (X X' : Fin k → ℕ), (∀ j, below par home e j → X j = X' j) →
      Bm e ((supp X).filter (fun j => j ∈ bel e)) =
      Bm e ((supp X').filter (fun j => j ∈ bel e)) := by
    intro e X X' h
    have h1 : (supp X).filter (fun j => j ∈ bel e) = (supp X').filter (fun j => j ∈ bel e) := by
      ext j
      simp only [Finset.mem_filter, mem_supp]
      by_cases hb : j ∈ bel e
      · rw [h j ((hbel e j).mp hb)]
      · simp [hb]
    rw [h1]
  obtain ⟨T, hTloc, hTsum⟩ := tree_thm (ZMod M) t (Fin k) (Finset (Fin k)) par home slots
    (fun x => (F (supp x) : ZMod M)) ind
    (fun e x => Bm e ((supp x).filter (fun j => j ∈ bel e)))
    (fun e b q => Em e b q) hpar0 hpar h0 hpos H1 H2
  refine ⟨fun i X s => (T i (ind X) s).val, ?_, ?_, ?_⟩
  · intro i X s
    exact ZMod.val_lt _
  · intro i X Y s v hXY hsv
    have h1 : T i (ind X) s = T i (ind Y) v :=
      hTloc i (ind X) (ind Y) s v (fun j hj => by simp only [ind, hXY j hj]) hsv
    simp only [h1]
  · intro X
    apply (ZMod.natCast_eq_natCast_iff' _ _ M).mp
    have h := hTsum (ind X)
    rw [supp_ind] at h
    rw [h]
    simp only [Nat.cast_sum, Nat.cast_prod, ZMod.natCast_zmod_val]

theorem bwd {t : ℕ} {B : Type} (par : Fin (t + 1) → Fin (t + 1)) (slots : Fin (t + 1) → ℕ)
    (hpos : ∀ i, 0 < slots i)
    [instS : Fintype ((x : Fin (t + 1)) → Fin (slots x))]
    (T : Fin (t + 1) → B → ((x : Fin (t + 1)) → Fin (slots x)) → ℕ)
    (hloc : ∀ j W s v, (∀ e, e ≠ 0 → (j = e ∨ par e = j) → s e = v e) → T j W s = T j W v)
    (i : Fin (t + 1)) :
    ∃ A C : Fin (slots i) → B → ℕ, ∀ X Y Z : B,
      (∀ j s, (∃ m : ℕ, par^[m] j = i) → T j Z s = T j X s) →
      (∀ j s, ¬ (∃ m : ℕ, par^[m] j = i) → T j Z s = T j Y s) →
      ∑ s, ∏ j, T j Z s = ∑ b, A b X * C b Y := by
  obtain rfl : instS = Pi.instFintype := Subsingleton.elim _ _
  obtain ⟨sub, hsub⟩ : ∃ sub : Fin (t + 1) → Prop, ∀ j, sub j ↔ ∃ m : ℕ, par^[m] j = i :=
    ⟨_, fun _ => Iff.rfl⟩
  have hsi : sub i := (hsub i).mpr ⟨0, rfl⟩
  have hup : ∀ e, sub (par e) → sub e := by
    intro e h
    obtain ⟨m, hm⟩ := (hsub _).mp h
    exact (hsub e).mpr ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  have hdown : ∀ e, sub e → e ≠ i → sub (par e) := by
    intro e h hne
    obtain ⟨m, hm⟩ := (hsub _).mp h
    cases m with
    | zero => exact absurd hm hne
    | succ m =>
      rw [Function.iterate_succ_apply] at hm
      exact (hsub _).mpr ⟨m, hm⟩
  refine ⟨fun b X => ∑ s ∈ Finset.univ.filter
        (fun s : ((x : Fin (t + 1)) → Fin (slots x)) =>
          s i = b ∧ ∀ e, ¬ sub e → s e = ⟨0, hpos e⟩),
      ∏ j ∈ Finset.univ.filter (fun j => sub j), T j X s,
    fun b Y => ∑ s ∈ Finset.univ.filter
        (fun s : ((x : Fin (t + 1)) → Fin (slots x)) =>
          s i = b ∧ ∀ e, sub e → e ≠ i → s e = ⟨0, hpos e⟩),
      ∏ j ∈ Finset.univ.filter (fun j => ¬ sub j), T j Y s, ?_⟩
  intro X Y Z hX hY
  have h1 : ∀ s : ((x : Fin (t + 1)) → Fin (slots x)), ∏ j, T j Z s =
      (∏ j ∈ Finset.univ.filter (fun j => sub j), T j X s) *
        ∏ j ∈ Finset.univ.filter (fun j => ¬ sub j), T j Y s := by
    intro s
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ sub]
    congr 1
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      exact hX j s ((hsub j).mp (Finset.mem_filter.mp hj).2)
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      exact hY j s (fun h => (Finset.mem_filter.mp hj).2 ((hsub j).mpr h))
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ (fun s : ((x : Fin (t + 1)) → Fin (slots x)) => s i)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun s => ((fun e => if sub e then s e else ⟨0, hpos e⟩),
      (fun e => if sub e ∧ e ≠ i then ⟨0, hpos e⟩ else s e)))
    (fun p e => if sub e then p.1 e else p.2 e) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s i = b := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [if_pos hsi]
      exact hs'
    · intro e he
      rw [if_neg he]
    · rw [if_neg (fun h => h.2 rfl)]
      exact hs'
    · intro e he hne
      rw [if_pos ⟨he, hne⟩]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [if_pos hsi]
    exact hp.1.1
  · intro s _
    funext e
    dsimp only
    by_cases he : sub e
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg (fun h => he h.1)]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hA1, hA2⟩, ⟨hC1, hC2⟩⟩ := hp
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · dsimp only
      by_cases he : sub e
      · rw [if_pos he, if_pos he]
      · rw [if_neg he]
        exact (hA2 e he).symm
    · dsimp only
      by_cases h1 : sub e ∧ e ≠ i
      · rw [if_pos h1]
        exact (hC2 e h1.1 h1.2).symm
      · rw [if_neg h1]
        by_cases he : sub e
        · rw [if_pos he]
          have hei : e = i := by
            by_contra hne
            exact h1 ⟨he, hne⟩
          rw [hei]
          exact hA1.trans hC1.symm
        · rw [if_neg he]
  · intro s _
    dsimp only
    congr 1
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj' : sub j := (Finset.mem_filter.mp hj).2
      apply hloc
      intro e _ hor
      have he : sub e := by
        rcases hor with h | h
        · rw [← h]
          exact hj'
        · apply hup
          rw [h]
          exact hj'
      simp only [he, ↓reduceIte]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj' : ¬ sub j := (Finset.mem_filter.mp hj).2
      apply hloc
      intro e _ hor
      have he : ¬ (sub e ∧ e ≠ i) := by
        rintro ⟨h1, h2⟩
        rcases hor with h | h
        · exact hj' (by rw [h]; exact h1)
        · exact hj' (by rw [← h]; exact hdown e h1 h2)
      simp only [he, ↓reduceIte]

theorem mem_cut {α : Type} [inst : DecidableEq α] (X Y Bl : Finset α) (j : α) :
    j ∈ X ∩ Bl ∪ Y \ Bl ↔ j ∈ X ∧ j ∈ Bl ∨ j ∈ Y ∧ j ∉ Bl := by
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]

end PEqualNP.Outside.L_lib_2760

theorem PEqualNP.Outside.L_lib_2760 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k t M : Nat), 2 ≤ M →
      let J := Fin (t+1)
      let B := Finset (Fin k)
      ∀ (par : J → J) (home : Fin k → J) (F : B → Nat),
        par 0 = 0 → (∀ i, i ≠ 0 → par i < i) →
        let below := fun i : J => (Finset.univ : B).filter (fun j =>
          ∃ m : Nat, (par^[m]) (home j) = i)
        let entry := fun (i : J) (X Y : B) => F ((X ∩ below i) ∪ (Y \ below i))
        ∀ slots : J → Nat, slots 0 = 1 → (∀ i, 0 < slots i) →
          let S := (i : J) → Fin (slots i)
          (∀ i, i ≠ 0 → ∃ A C : Fin (slots i) → B → Nat,
            ∀ X Y, entry i X Y % M = (∑ b, A b X * C b Y) % M) ↔
          ∃ T : J → B → S → Nat,
            (∀ i X s, T i X s < M) ∧
            (∀ i X Y s v, (∀ j, home j = i → (j ∈ X ↔ j ∈ Y)) →
              (∀ e, e ≠ 0 → (i = e ∨ par e = i) → s e = v e) →
              T i X s = T i Y v) ∧
            ∀ X, F X % M = (∑ s : S, ∏ i : J, T i X s) % M
  ) := by
  intro k t M hM J B par home F hpar0 hpar below entry slots h0 hpos S
  have hbel : ∀ i j, j ∈ below i ↔ ∃ m : ℕ, par^[m] (home j) = i := by
    intro i j
    simp [below]
  constructor
  · intro hyp
    refine PEqualNP.Outside.L_lib_2760.fwd (instS := _) k t M hM par home F hpar0 hpar below hbel entry
      ?_ slots h0 hpos hyp
    intro i X Y Z hZ
    simp only [entry]
    congr 1
    ext j
    rw [hZ]
    exact PEqualNP.Outside.L_lib_2760.mem_cut (inst := _) X Y (below i) j
  · rintro ⟨T, _, hTloc, hTsum⟩ i _
    obtain ⟨A, C, hAC⟩ := PEqualNP.Outside.L_lib_2760.bwd (instS := _) par slots hpos T
      (fun j W s v h => hTloc j W W s v (fun _ _ => Iff.rfl) h) i
    refine ⟨A, C, fun X Y => ?_⟩
    simp only [entry]
    rw [hTsum]
    refine congrArg (fun x => x % M) (hAC X Y _ ?_ ?_)
    · intro j s hj
      apply hTloc
      · intro j' hj'
        have hb : j' ∈ below i := by
          rw [hbel, hj']
          exact hj
        refine Iff.trans (PEqualNP.Outside.L_lib_2760.mem_cut (inst := _) X Y (below i) j') ?_
        tauto
      · intro e _ _
        rfl
    · intro j s hj
      apply hTloc
      · intro j' hj'
        have hb : j' ∉ below i := by
          rw [hbel, hj']
          exact hj
        refine Iff.trans (PEqualNP.Outside.L_lib_2760.mem_cut (inst := _) X Y (below i) j') ?_
        tauto
      · intro e _ _
        rfl
