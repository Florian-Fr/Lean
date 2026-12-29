module

public import TopComb.BierSymmetry.CentralSymmetry

/-!
# Suspensions of centrally symmetric spheres

The suspension of a complex `K` has two further vertices, and its faces are the faces of `K` with at
most one of them added. If `K` is polytopal, so is the suspension, as the boundary of a bipyramid.
If the suspension is the boundary of a centrally symmetric polytope, so is `K`: the two new
vertices are antipodal, and the polytope is projected along the line through them.

## Main results

* `TopComb.BierSymmetry.isPolytopal_suspension`,
  `TopComb.BierSymmetry.isCsPolytopal_of_suspension`,
  `TopComb.BierSymmetry.IsCsNeighborly.suspension`: **Proposition 3.7 of arXiv:2608.07233**.

## References

* T. Holleben, Y. Yang, *Polytopal Bier spheres and nonrealizable central symmetries*,
  arXiv:2608.07233, Section 3.2.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.BierSymmetry

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

theorem inl_mem_vertices_suspension (b : Bool) : Sum.inl b ∈ K.suspension.vertices := by
  change ({.inl b} : Finset (Bool ⊕ V)) ∈ K.suspension
  have h : ({.inl b} : Finset (Bool ⊕ V)).toLeft = {b} := by ext; simp
  have h' : ({.inl b} : Finset (Bool ⊕ V)).toRight = ∅ := by ext; simp
  rw [mem_suspension_iff, h, h']
  exact ⟨singleton_nonempty _, by cases b <;> decide, .inl rfl⟩

theorem inr_mem_vertices_suspension {v : V} :
    Sum.inr v ∈ K.suspension.vertices ↔ v ∈ K.vertices := by
  change ({.inr v} : Finset (Bool ⊕ V)) ∈ K.suspension ↔ {v} ∈ K
  have h : ({.inr v} : Finset (Bool ⊕ V)).toLeft = ∅ := by ext; simp
  have h' : ({.inr v} : Finset (Bool ⊕ V)).toRight = {v} := by ext; simp
  rw [mem_suspension_iff, h, h']
  simp only [singleton_nonempty, singleton_ne_empty, false_or, true_and, and_iff_right_iff_imp]
  exact fun _ => by decide

theorem vertices_suspension_eq_univ (h : K.vertices = Set.univ) :
    K.suspension.vertices = Set.univ := Set.eq_univ_of_forall fun v => by
  rcases v with b | v
  · exact inl_mem_vertices_suspension b
  · exact inr_mem_vertices_suspension.mpr (h ▸ Set.mem_univ v)

theorem insert_inl_mem_suspension [DecidableEq V] {σ : Finset V} (hσ : σ ∈ K) (b : Bool) :
    insert (Sum.inl b) (σ.map .inr) ∈ K.suspension := by
  have h : (insert (Sum.inl b) (σ.map .inr) : Finset (Bool ⊕ V)).toLeft = {b} := by ext; simp
  have h' : (insert (Sum.inl b) (σ.map .inr) : Finset (Bool ⊕ V)).toRight = σ := by ext; simp
  rw [mem_suspension_iff, h, h']
  exact ⟨insert_nonempty _ _, by cases b <;> decide, .inr hσ⟩

theorem map_inr_mem_suspension {σ : Finset V} (hσ : σ.Nonempty) :
    (σ.map .inr : Finset (Bool ⊕ V)) ∈ K.suspension ↔ σ ∈ K := by
  have h : (σ.map .inr : Finset (Bool ⊕ V)).toLeft = ∅ := by ext; simp
  have h' : (σ.map .inr : Finset (Bool ⊕ V)).toRight = σ := by ext; simp
  rw [mem_suspension_iff, h, h']
  simp only [map_nonempty, hσ, hσ.ne_empty, false_or, true_and, and_iff_right_iff_imp]
  exact fun _ => by decide

/-- **Proposition 3.7 of arXiv:2608.07233**, first part: the suspension of a polytopal complex is
polytopal. -/
theorem isPolytopal_suspension [Finite V] (h : IsPolytopal K) : IsPolytopal K.suspension := by
  classical
  obtain ⟨n, p, hp⟩ := isPolytopal_iff.mp h
  let q : Bool ⊕ V → EuclideanSpace ℝ (Fin n) × ℝ
    | .inl b => (0, if b then 1 else -1)
    | .inr v => (p v, 0)
  have hinl : ∀ (g : Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ)) b,
      g (q (.inl b)) = if b then g (0, 1) else -g (0, 1) := fun g b => by
    cases b
    · rw [← map_neg]
      simp [q]
    · rfl
  refine IsPolarSupport.isPolytopal (p := q)
    ⟨fun g hg => ?_, fun g hg σ hσ hσg => ?_, fun σ hσ => ?_⟩
  · have h₁ := hg _ (inl_mem_vertices_suspension true)
    have h₂ := hg _ (inl_mem_vertices_suspension false)
    simp only [hinl, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
    have h₀ : g (0, 1) = 0 := by linarith
    rintro (b | v) hv
    · rw [hinl, h₀]
      simp
    · exact hp.eq_zero (g ∘ₗ LinearMap.inl ℝ _ ℝ)
        (fun w hw => hg (.inr w) (inr_mem_vertices_suspension.mpr hw)) v
        (inr_mem_vertices_suspension.mp hv)
  · refine mem_suspension_iff.mpr ⟨hσ, fun he => ?_, ?_⟩
    · have h₁ := (hσg (.inl true) (mem_toLeft.mp (he ▸ by simp))).2
      have h₂ := (hσg (.inl false) (mem_toLeft.mp (he ▸ by simp))).2
      simp only [hinl, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
      linarith
    · refine σ.toRight.eq_empty_or_nonempty.imp_right fun hne => ?_
      refine hp.mem (g ∘ₗ LinearMap.inl ℝ _ ℝ)
        (fun w hw => hg (.inr w) (inr_mem_vertices_suspension.mpr hw)) _ hne fun v hv => ?_
      have := hσg _ (mem_toRight.mp hv)
      exact ⟨inr_mem_vertices_suspension.mp this.1, this.2⟩
  · obtain ⟨-, hl, hr⟩ := mem_suspension_iff.mp hσ
    obtain ⟨g, h₁, h₂⟩ : ∃ g : Dual ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ v ∈ σ.toRight, g (p v) = 1) ∧ ∀ v ∈ K.vertices, v ∉ σ.toRight → g (p v) < 1 := by
      rcases hr with hr | hr
      · exact ⟨0, by simp [hr], by simp⟩
      · exact hp.exists_dual _ hr
    let s : ℝ := if true ∈ σ.toLeft then 1 else if false ∈ σ.toLeft then -1 else 0
    let G : Dual ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
      g ∘ₗ LinearMap.fst ℝ _ ℝ + s • LinearMap.snd ℝ _ ℝ
    have hGr : ∀ v, G (q (.inr v)) = g (p v) := fun v => by simp [G, q]
    have hGl : ∀ b, G (q (.inl b)) = if b then s else -s := fun b => by
      cases b <;> simp [G, q]
    refine ⟨G, ?_, ?_⟩
    · rintro (b | v) hv
      · rw [hGl]
        have hb := mem_toLeft.mpr hv
        cases b
        · have ht : true ∉ σ.toLeft := fun ht => hl (by ext b; cases b <;> simp_all)
          simp only [s, ht, hb, ite_true, ite_false, Bool.false_eq_true, neg_neg]
        · simp only [s, hb, ite_true]
      · rw [hGr]
        exact h₁ v (mem_toRight.mpr hv)
    · rintro (b | v) hv hvσ
      · rw [hGl]
        have hb : b ∉ σ.toLeft := fun h => hvσ (mem_toLeft.mp h)
        cases b
        · by_cases ht : true ∈ σ.toLeft <;>
            simp only [s, ht, hb, ite_true, ite_false, Bool.false_eq_true] <;> norm_num
        · by_cases ht : false ∈ σ.toLeft <;>
            simp only [s, ht, hb, ite_true, ite_false] <;> norm_num
      · rw [hGr]
        exact h₂ v (inr_mem_vertices_suspension.mp hv) fun h => hvσ (mem_toRight.mp h)

/-- **Proposition 3.7 of arXiv:2608.07233**, second part: if the suspension of a complex is
cs-polytopal, then so is the complex. -/
theorem isCsPolytopal_of_suspension [Finite V] (h : IsCsPolytopal K.suspension) :
    IsCsPolytopal K := by
  classical
  obtain ⟨n, p, hp, hneg⟩ := isCsPolytopal_iff.mp h
  have hbool := fun b => inl_mem_vertices_suspension (K := K) b
  -- adjacent vertices are not antipodal
  have hadj : ∀ v w, ({v, w} : Finset (Bool ⊕ V)) ∈ K.suspension → p w ≠ -p v := by
    intro v w hvw he
    obtain ⟨g, hg, -⟩ := hp.exists_dual _ hvw
    have h₁ := hg v (by simp)
    have h₂ := hg w (by simp)
    rw [he, map_neg, h₁] at h₂
    norm_num at h₂
  have hadj' : ∀ b, ∀ v ∈ K.vertices, p (.inr v) ≠ -p (.inl b) := fun b v hv =>
    hadj _ _ (by simpa using insert_inl_mem_suspension (show {v} ∈ K from hv) b)
  have hpole : p (.inl false) = -p (.inl true) := by
    obtain ⟨w, hw, he⟩ := hneg _ (hbool true)
    rcases w with b | v
    · cases b
      · exact he
      · exact (hadj (.inl true) (.inl true) (by simpa using hbool true) he).elim
    · exact (hadj' true v (inr_mem_vertices_suspension.mp hw) he).elim
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {p (.inl true)}
  have hzero : ∀ (g : Dual ℝ (EuclideanSpace ℝ (Fin n) ⧸ S)) b, g (S.mkQ (p (.inl b))) = 0 := by
    intro g b
    have h₁ : S.mkQ (p (.inl true)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.mem_span_singleton_self _)
    cases b
    · rw [hpole, map_neg, h₁, neg_zero, map_zero]
    · rw [h₁, map_zero]
  have hall : ∀ (g : Dual ℝ (EuclideanSpace ℝ (Fin n) ⧸ S)) (r : ℝ), 0 ≤ r →
      (∀ v ∈ K.vertices, g (S.mkQ (p (.inr v))) ≤ r) →
      ∀ v ∈ K.suspension.vertices, (g ∘ₗ S.mkQ) (p v) ≤ r := by
    rintro g r hr hg (b | v) hv
    · exact (hzero g b).trans_le hr
    · exact hg v (inr_mem_vertices_suspension.mp hv)
  refine IsPolarSupport.isCsPolytopal (p := fun v => S.mkQ (p (.inr v)))
    ⟨fun g hg v hv => ?_, fun g hg σ hσ hσg => ?_, fun σ hσ => ?_⟩ fun v hv => ?_
  · exact hp.eq_zero (g ∘ₗ S.mkQ) (hall g 0 le_rfl hg) (.inr v) (inr_mem_vertices_suspension.mpr hv)
  · refine (map_inr_mem_suspension hσ).mp (hp.mem (g ∘ₗ S.mkQ) (hall g 1 zero_le_one hg) _
      (map_nonempty.mpr hσ) fun w hw => ?_)
    obtain ⟨v, hvσ, rfl⟩ := mem_map.mp hw
    exact ⟨inr_mem_vertices_suspension.mpr (hσg v hvσ).1, (hσg v hvσ).2⟩
  · obtain ⟨g₁, h₁, h₁'⟩ := hp.exists_dual _ (insert_inl_mem_suspension hσ true)
    obtain ⟨g₂, h₂, h₂'⟩ := hp.exists_dual _ (insert_inl_mem_suspension hσ false)
    have ha : g₂ (p (.inl true)) = -1 := by
      have := h₂ (.inl false) (by simp)
      rw [hpole, map_neg] at this
      linarith
    have hker : S ≤ LinearMap.ker ((1 / 2 : ℝ) • (g₁ + g₂)) := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.smul_apply,
        LinearMap.add_apply, h₁ _ (by simp), ha]
      norm_num
    have happ : ∀ v, S.liftQ _ hker (S.mkQ (p (.inr v))) =
        1 / 2 * (g₁ (p (.inr v)) + g₂ (p (.inr v))) := fun v => rfl
    refine ⟨S.liftQ _ hker, fun v hv => ?_, fun v hv hvσ => ?_⟩
    · rw [happ, h₁ _ (by simp [hv]), h₂ _ (by simp [hv])]
      norm_num
    · have e₁ := h₁' (.inr v) (inr_mem_vertices_suspension.mpr hv) (by simp [hvσ])
      have e₂ := h₂' (.inr v) (inr_mem_vertices_suspension.mpr hv) (by simp [hvσ])
      rw [happ]
      linarith
  · obtain ⟨w, hw, he⟩ := hneg _ (inr_mem_vertices_suspension.mpr hv)
    rcases w with b | w
    · exact (hadj' b v hv (by rw [he, neg_neg])).elim
    · exact ⟨w, inr_mem_vertices_suspension.mp hw, by rw [he, map_neg]⟩

/-! ### Symmetry and neighborliness -/

variable [DecidableEq V] {ι : V → V} {k : ℕ}

/-- A central symmetry of `K` and the exchange of the two new vertices give a central symmetry of
the suspension. -/
theorem IsCentralSymmetry.suspension (h : IsCentralSymmetry K ι) :
    IsCentralSymmetry K.suspension (Sum.map not ι) := by
  have hl : ∀ σ : Finset (Bool ⊕ V), (σ.image (Sum.map not ι)).toLeft = σ.toLeft.image not :=
    fun σ => by ext b; simp
  have hr : ∀ σ : Finset (Bool ⊕ V), (σ.image (Sum.map not ι)).toRight = σ.toRight.image ι :=
    fun σ => by ext b; simp
  have hnot : ∀ s : Finset Bool, s.image not = {false, true} ↔ s = {false, true} := by decide
  have hne : ∀ s : Finset Bool, s ≠ {false, true} → s.Nonempty → s.image not ≠ s := by decide
  refine ⟨fun v hv => ?_, fun σ hσ => ?_, fun σ hσ he => ?_⟩
  · rcases v with b | v
    · simp
    · simp [h.involutive v (inr_mem_vertices_suspension.mp hv)]
  · obtain ⟨h₁, h₂, h₃⟩ := mem_suspension_iff.mp hσ
    rw [mem_suspension_iff, hl, hr, Ne, hnot]
    exact ⟨h₁.image _, h₂, h₃.imp (fun h => by rw [h, image_empty]) (h.image_mem _)⟩
  · obtain ⟨⟨v, hv⟩, h₂, h₃⟩ := mem_suspension_iff.mp hσ
    rcases v with b | v
    · exact hne _ h₂ ⟨b, mem_toLeft.mpr hv⟩ (by rw [← hl, he])
    · have hv := mem_toRight.mpr hv
      exact h.image_ne _ (h₃.resolve_left (ne_empty_of_mem hv)) (by rw [← hr, he])

/-- **Proposition 3.7 of arXiv:2608.07233**, third part: the suspension of a cs `k`-neighborly
complex with at least `2k` vertices is cs `k`-neighborly. -/
theorem IsCsNeighborly.suspension [Finite V] (h : IsCsNeighborly K ι k) (hk : 1 ≤ k)
    (hkv : 2 * k ≤ K.vertices.ncard) : IsCsNeighborly K.suspension (Sum.map not ι) k := by
  refine ⟨h.isCentralSymmetry.suspension, fun σ hσ hc hfree => ?_⟩
  refine mem_suspension_iff.mpr ⟨card_pos.mp (by omega), fun he => ?_, ?_⟩
  · exact hfree (.inl true) (mem_toLeft.mp (he ▸ by simp)) (by
      simpa using mem_toLeft.mp (he ▸ by simp : false ∈ σ.toLeft))
  · refine σ.toRight.eq_empty_or_nonempty.imp_right fun hne => ?_
    have hcard := card_toLeft_add_card_toRight (u := σ)
    refine h.mem_of_card_le hkv hne (fun v hv => ?_) (fun v hv hv' => ?_) (by omega)
    · exact inr_mem_vertices_suspension.mp (hσ _ (mem_toRight.mp hv))
    · exact hfree (.inr v) (mem_toRight.mp hv) (by simpa using hv')

end TopComb.BierSymmetry
