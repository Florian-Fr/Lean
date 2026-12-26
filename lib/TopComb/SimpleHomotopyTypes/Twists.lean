module

public import TopComb.SimpleHomotopyTypes.RelativeHomotopies

/-!
# Twisting the suspension

Let `K` be a finite complex with path connected polyhedron, and let `W = ΣP ∪ edge ∪ K` be the
complex `TopComb.SimpleHomotopy.wedge P K y`.

* `TopComb.SimpleHomotopy.exists_wedge_map`: a simple class `|K| → |R|` extends to a simple class
  `|ΣP ∪ edge ∪ K| → |ΣP ∪ edge ∪ R|` that is the identity on the suspension;
* `TopComb.SimpleHomotopy.Att.exists_wedge`: attaching a cone over `P` along a map that is
  homotopic to a constant map gives `W`, up to simple classes;
* `TopComb.SimpleHomotopy.exists_twist`: for every class `u : |ΣP| → |K|` there is a simple class
  `α : |W| → |W|` that is the identity on `K` and has the following property. If `F : |W| → Q` is a
  map to a simply connected space whose restriction to the suspension is `F ∘ u`, then
  `F ∘ α` is homotopic to a constant map on the suspension.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

section Twist

variable {π α β ρ : Type} [DecidableEq π] [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
  {P : AbstractSimplicialComplex π} {K : PreAbstractSimplicialComplex α}
  {R : PreAbstractSimplicialComplex β} {y : α} {z : β}

omit [DecidableEq α] in
theorem polyMap_apply_congr {f g : α → β} (hf : MapsFaces f K R) (hg : MapsFaces g K R)
    {x : Poly K} (h : ∀ v ∈ x.1.1.support, f v = g v) : polyMap f hf x = polyMap g hg x :=
  poly_ext ((polyMap_val _ _ _).trans
    ((Finsupp.mapDomain_congr h).trans (polyMap_val _ _ _).symm))

theorem joined_of_cls_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : cls f = cls g) (x : X) : Joined (f x) (g x) := by
  obtain ⟨H⟩ := SimpleHomotopy.cls_eq.1 h
  exact ⟨H.evalAt x⟩

variable (y) in
/-- The enumeration of the vertices of the edge of the wedge. -/
def edgeMap : Fin 2 → (π ⊕ Bool) ⊕ α := ![.inl (.inr true), .inr y]

omit [DecidableEq π] [DecidableEq α] in
theorem edgeMap_injective : Function.Injective (edgeMap (π := π) y) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [edgeMap] at h ⊢

theorem image_edgeMap :
    Finset.univ.image (edgeMap (π := π) y) = {.inl (.inr true), .inr y} := by
  ext x
  simp [edgeMap, eq_comm]

/-- The wedge arises from the disjoint union by attaching a cone over two points. -/
theorem att_edge [Finite π] (hK : K.faces.Finite) (hy : ({y} : Finset α) ∈ K) :
    Att (Sph 1) (disjSum (susp' P) K) (cls (polyMap (edgeMap (π := π) y ∘ Subtype.val)
      (mapsFaces_of_map_le (map_sph_le edgeMap_injective
        (image_edgeMap (π := π) (y := y) ▸ bdry_edge_le hy))))) (wedge P K y)
      (cls (polyIncl le_sup_left)) := by
  refine att_simplex (finite_disjSum finite_susp hK) (by simp) ?_ (bdry_edge_le hy)
    (edgeMap_injective.comp Subtype.val_injective)
    ((map_sph edgeMap_injective).trans (congrArg _ image_edgeMap))
  rintro (h | h)
  · exact Finset.notMem_empty y ((mem_map_inl.1 h).2 ▸ Finset.mem_toRight.2 (by simp))
  · exact Finset.notMem_empty (.inr true) ((mem_map_inr.1 h).2 ▸ Finset.mem_toLeft.2 (by simp))

/-- **A simple class extends to the wedges with the suspension.** -/
theorem exists_wedge_map [Finite π] {κ : Cls (Poly K) (Poly R)} (hκ : IsSimple K R κ)
    [PathConnectedSpace (Poly R)] (hy : ({y} : Finset α) ∈ K) (hz : ({z} : Finset β) ∈ R) :
    ∃ φ : Cls (Poly (wedge P K y)) (Poly (wedge P R z)), IsSimple (wedge P K y) (wedge P R z) φ ∧
      φ ⊚ wedgeInl P K y = wedgeInl P R z ∧ φ ⊚ wedgeInr P K y = wedgeInr P R z ⊚ κ := by
  obtain ⟨κ', h₁, h₂, h₃⟩ := hκ.exists_disjSum (finite_susp (P := P))
  have a := att_edge (P := P) hκ.finite.1 hy
  have b := att_edge (P := P) hκ.finite.2 hz
  have key : κ' ⊚ cls (polyMap (edgeMap (π := π) y ∘ Subtype.val) (mapsFaces_of_map_le
      (map_sph_le edgeMap_injective (image_edgeMap (π := π) (y := y) ▸ bdry_edge_le hy)))) =
      cls (polyMap (edgeMap (π := π) z ∘ Subtype.val) (mapsFaces_of_map_le
        (map_sph_le edgeMap_injective
          (image_edgeMap (π := π) (y := z) ▸ bdry_edge_le (P := P) hz)))) := by
    obtain ⟨h, rfl⟩ := exists_cls κ'
    obtain ⟨k, rfl⟩ := exists_cls κ
    rw [cls_comp] at h₂ h₃ ⊢
    rw [cls_comp] at h₃
    have := discreteTopology_poly (K := (Sph 1).toPreAbstractSimplicialComplex)
      fun s hs => card_le_of_mem_sph hs
    refine SimpleHomotopy.cls_eq.2 (homotopic_of_joined fun x => ?_)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1
      (le_antisymm (card_le_of_mem_sph x.2)
        (Finset.card_pos.2 (nonempty_of_mem ((mem_poly ..).1 x.2))))
    have hs₁ : (polyMap (edgeMap (π := π) y ∘ Subtype.val) (mapsFaces_of_map_le
      (map_sph_le edgeMap_injective (image_edgeMap (π := π) (y := y) ▸
        bdry_edge_le (P := P) hy))) x).1.1.support = {edgeMap y v.1} := by
      rw [support_polyMap, hv, Finset.image_singleton]
      rfl
    have hs₂ : (polyMap (edgeMap (π := π) z ∘ Subtype.val) (mapsFaces_of_map_le
      (map_sph_le edgeMap_injective (image_edgeMap (π := π) (y := z) ▸
        bdry_edge_le (P := P) hz))) x).1.1.support = {edgeMap z v.1} := by
      rw [support_polyMap, hv, Finset.image_singleton]
      rfl
    have hv' : v.1 = 0 ∨ v.1 = 1 := (by decide : ∀ w : Fin 2, w = 0 ∨ w = 1) v.1
    rw [ContinuousMap.comp_apply]
    rcases hv' with hv' | hv'
    · rw [hv'] at hs₁ hs₂
      have hJ : ({.inl (.inr true)} : Finset ((π ⊕ Bool) ⊕ α)) ∈ (susp' P).map Sum.inl :=
        mem_map_iff.2 ⟨{.inr true}, (susp P).singleton_mem _, by simp⟩
      obtain ⟨q, hq⟩ := exists_polyMap_eq Sum.inl_injective mapsFaces_inl
        (hs₁.symm ▸ hJ : _ ∈ (susp' P).map Sum.inl)
      have h₄ := joined_of_cls_eq h₂ q
      rw [ContinuousMap.comp_apply, hq] at h₄
      have h₅ : q.1.1.support = {.inr true} := by
        have h₆ := congrArg (fun p => p.1.1.support) hq
        rw [support_polyMap, hs₁] at h₆
        exact Finset.image_injective Sum.inl_injective (h₆.trans (by simp [edgeMap]))
      have h₆ : polyMap Sum.inl (mapsFaces_inl (K := R)) q = _ :=
        eq_of_support_eq_singleton (by rw [support_polyMap, h₅, Finset.image_singleton]; rfl) hs₂
      exact h₆ ▸ h₄
    · rw [hv'] at hs₁ hs₂
      have hJ : ({.inr y} : Finset ((π ⊕ Bool) ⊕ α)) ∈ K.map Sum.inr :=
        mem_map_iff.2 ⟨{y}, hy, by simp⟩
      have hJ' : ({.inr z} : Finset ((π ⊕ Bool) ⊕ β)) ∈ R.map Sum.inr :=
        mem_map_iff.2 ⟨{z}, hz, by simp⟩
      obtain ⟨q, hq⟩ := exists_polyMap_eq Sum.inr_injective (mapsFaces_inr (J := susp' P))
        (hs₁.symm ▸ hJ : _ ∈ K.map Sum.inr)
      obtain ⟨q', hq'⟩ := exists_polyMap_eq Sum.inr_injective (mapsFaces_inr (J := susp' P))
        (hs₂.symm ▸ hJ' : _ ∈ R.map Sum.inr)
      have h₄ := joined_of_cls_eq h₃ q
      rw [ContinuousMap.comp_apply, hq] at h₄
      refine h₄.trans ?_
      rw [← hq']
      exact (PathConnectedSpace.joined (k q) q').map
        (polyMap Sum.inr (mapsFaces_inr (J := susp' P) (K := R))).continuous
  rw [← key] at b
  obtain ⟨φ, hφ, h₄⟩ := a.simpleUnder h₁ b
  refine ⟨φ, hφ, ?_, ?_⟩
  · have h₅ := congrArg (· ⊚ cls (polyMap Sum.inl mapsFaces_inl)) h₄
    simp only [comp_assoc, h₂] at h₅
    rw [cls_comp, cls_comp] at h₅
    exact h₅
  · have h₅ := congrArg (· ⊚ cls (polyMap Sum.inr mapsFaces_inr)) h₄
    simp only [comp_assoc, h₃] at h₅
    rw [cls_comp, ← comp_assoc, cls_comp] at h₅
    exact h₅

/-! ### Suspensions as subcomplexes -/

theorem mapsFaces_susp_inl :
    MapsFaces Sum.inl P.toPreAbstractSimplicialComplex (susp' P) := fun t ht => by
  have hl : (t.image (Sum.inl : π → π ⊕ Bool)).toLeft = t := by ext; simp
  exact ⟨(nonempty_of_mem ht).image _, hl.symm ▸ aug_of_mem ht, fun c hc => by simp at hc⟩


/-- The map of the vertices of the suspension that sends the first suspension point to the image of
the suspension point `b`, and the second one to `v`. -/
def replace (e : π ⊕ Bool → ρ) (v : ρ) (b : Bool) : π ⊕ Bool → ρ :=
  Sum.elim (e ∘ Sum.inl) fun c => if c then e (.inr b) else v

section Replace

variable {S : PreAbstractSimplicialComplex ρ} {e : π ⊕ Bool → ρ} {v : ρ}

omit [DecidableEq π] [DecidableEq ρ] in
theorem replace_injective (he : Function.Injective e) (hv : ∀ x, e x ≠ v) (b : Bool) :
    Function.Injective (replace e v b) := by
  rintro (a | a | a) (c | c | c) h
  · exact he h
  · exact (hv _ h).elim
  · exact Sum.inl_ne_inr (he h) |>.elim
  · exact (hv _ h.symm).elim
  · rfl
  · exact (hv _ h.symm).elim
  · exact Sum.inr_ne_inl (he h) |>.elim
  · exact (hv _ h).elim
  · rfl

theorem image_replace_mem (heS : (susp' P).map e ≤ S) (b : Bool) {s : Finset (π ⊕ Bool)}
    (hs : s ∈ susp' P) (hs' : .inr false ∉ s) : s.image (replace e v b) ∈ S := by
  have h₁ : s.image (Sum.map id fun _ => b) ∈ susp' P := by
    have hl : (s.image (Sum.map id fun _ : Bool => b)).toLeft = s.toLeft := by ext; simp
    have hr : ∀ c ∈ (s.image (Sum.map id fun _ : Bool => b)).toRight, c = b := fun c hc => by
      obtain ⟨a | a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hc)
      · simp at ha
      · exact (Sum.inr_injective ha).symm
    exact ⟨hs.1.image _, hl ▸ hs.2.1, fun c hc c' hc' => (hr c hc).trans (hr c' hc').symm⟩
  have h₂ : s.image (replace e v b) = (s.image (Sum.map id fun _ => b)).image e := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    rcases x with a | a | a
    · rfl
    · exact (hs' hx).elim
    · rfl
  exact h₂ ▸ heS (mem_map_iff.2 ⟨_, h₁, rfl⟩)

/-- The union of `S` and the image of the suspension under `replace e v b` is the union of `S` and
a cone with apex `v`. -/
theorem sup_map_replace (heS : (susp' P).map e ≤ S) (b : Bool) :
    S ⊔ (susp' P).map (replace e v b) =
      S ⊔ coneOn (P.toPreAbstractSimplicialComplex.map (e ∘ Sum.inl)) v := by
  have hP := mapsFaces_susp_inl (P := P)
  refine le_antisymm (sup_le le_sup_left fun s hs => ?_) (sup_le le_sup_left fun s hs => ?_)
  · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    by_cases h : .inr false ∈ t
    · refine .inr (mem_coneOn_iff.2 (.inr ?_))
      have h₁ : t.image (replace e v b) = insert v (t.toLeft.image (e ∘ Sum.inl)) := by
        ext x
        rw [Finset.mem_image, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨a | c, ha, rfl⟩
          · exact .inr ⟨a, Finset.mem_toLeft.2 ha, rfl⟩
          · have := ht.2.2 _ (Finset.mem_toRight.2 ha) _ (Finset.mem_toRight.2 h)
            subst this
            exact .inl rfl
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact ⟨_, h, rfl⟩
          · exact ⟨.inl a, Finset.mem_toLeft.1 ha, rfl⟩
      rcases t.toLeft.eq_empty_or_nonempty with h₂ | h₂
      · exact .inl (by rw [h₁, h₂]; rfl)
      · exact .inr ⟨_, mem_map_iff.2 ⟨_, ht.2.1 h₂, rfl⟩, h₁⟩
    · exact .inl (image_replace_mem heS b ht h)
  · rcases mem_coneOn_iff.1 hs with h | rfl | ⟨r, h, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      refine .inl (heS (mem_map_iff.2 ⟨_, hP t ht, ?_⟩))
      rw [Finset.image_image]
    · exact .inr (mem_map_iff.2 ⟨{.inr false}, (susp P).singleton_mem _, by simp [replace]⟩)
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      refine .inr (mem_map_iff.2 ⟨insert (.inr false) (t.image Sum.inl),
        insert_mem_susp (hP t ht) (by simp), ?_⟩)
      rw [Finset.image_insert, Finset.image_image]
      rfl

end Replace

omit [DecidableEq α] [DecidableEq β] in
theorem pathConnectedSpace_of_isSimple {κ : Cls (Poly K) (Poly R)} (hκ : IsSimple K R κ)
    [PathConnectedSpace (Poly K)] : PathConnectedSpace (Poly R) := by
  obtain ⟨e, -⟩ := hκ.isEquiv.nonempty
  exact e.pathConnectedSpace

/-- The common part of the proofs of `Att.exists_wedge` and `exists_twist`. -/
theorem exists_wedge_literal [Finite π] (hK : K.faces.Finite) (hy : ({y} : Finset α) ∈ K)
    [PathConnectedSpace (Poly K)] (u : Cls (Poly (susp' P)) (Poly K)) :
    ∃ (ρ : Type) (_ : DecidableEq ρ) (S : PreAbstractSimplicialComplex ρ) (v : ρ)
      (κ : Cls (Poly K) (Poly S)) (e : π ⊕ Bool → ρ) (h : (susp' P).map e ≤ S)
      (N : PreAbstractSimplicialComplex ρ) (hSN : S ≤ N)
      (hN : ∀ b, MapsFaces (replace e v b) (susp' P) N),
      ({v} : Finset ρ) ∉ S ∧ IsSimple K S κ ∧ Function.Injective e ∧
      N = S ⊔ coneOn (P.toPreAbstractSimplicialComplex.map (e ∘ Sum.inl)) v ∧
      κ ⊚ u = cls (polyMap e (mapsFaces_of_map_le h)) ∧
      ∀ b, ∃ ψ : Cls (Poly (wedge P K y)) (Poly N), IsSimple (wedge P K y) N ψ ∧
        ψ ⊚ wedgeInr P K y = cls (polyIncl hSN) ⊚ κ ∧
        ψ ⊚ wedgeInl P K y = cls (polyMap (replace e v b) (hN b)) := by
  obtain ⟨ρ, _, S, v, -, κ, e, -, h, -, -, hv, -, hκ, he, -, -, hu, -⟩ :=
    exists_literal₂ (T₁ := susp P) (T₂ := susp P) hK u u
  have := pathConnectedSpace_of_isSimple hκ
  have hev : ∀ x, e x ≠ v := fun x hx => hv (h (mem_map_iff.2
    ⟨{x}, (susp P).singleton_mem x, by simp [hx]⟩))
  refine ⟨ρ, inferInstance, S, v, κ, e, h, _, le_sup_left, fun b => ?_, hv, hκ, he, rfl, hu,
    fun b => ?_⟩
  · rw [← sup_map_replace h b]
    exact mapsFaces_of_map_le le_sup_right
  · have hyS : ({replace e v b (.inr true)} : Finset ρ) ∈ S :=
      h (mem_map_iff.2 ⟨{.inr b}, (susp P).singleton_mem _, by simp [replace]⟩)
    obtain ⟨φ, h₁, h₂, h₃⟩ := exists_wedge_simple (P := P) hκ.finite.2
      (replace_injective he hev b) hv fun s hs hs' => image_replace_mem h b hs hs'
    obtain ⟨χ, h₄, h₅, h₆⟩ := exists_wedge_map (P := P) hκ hy hyS
    have key : ∀ (N : PreAbstractSimplicialComplex ρ) (hN : S ⊔ (susp' P).map (replace e v b) = N)
        (h₇ : S ≤ N) (h₈ : MapsFaces (replace e v b) (susp' P) N),
        ∃ ψ : Cls (Poly (wedge P K y)) (Poly N), IsSimple (wedge P K y) N ψ ∧
          ψ ⊚ wedgeInr P K y = cls (polyIncl h₇) ⊚ κ ∧
          ψ ⊚ wedgeInl P K y = cls (polyMap (replace e v b) h₈) := by
      rintro N rfl h₇ h₈
      exact ⟨φ ⊚ χ, h₁.comp h₄, by rw [comp_assoc, h₆, comp_comp_eq h₂],
        by rw [comp_assoc, h₅, h₃]⟩
    exact key _ (sup_map_replace h b) _ _

theorem isNull_susp_inl [Finite π] :
    IsNull (cls (polyMap Sum.inl (mapsFaces_susp_inl (P := P)))) := by
  have hc : MapsFaces (fun _ : π => (.inr true : π ⊕ Bool)) P.toPreAbstractSimplicialComplex
      (susp' P) := fun s hs => by
    rw [Finset.image_const (nonempty_of_mem hs)]
    exact (susp P).singleton_mem _
  obtain ⟨p₀, hp₀⟩ := exists_support_eq (S := susp' P) ((susp P).singleton_mem (.inr true))
  refine ⟨p₀, (cls_polyMap_eq (Set.toFinite _) mapsFaces_susp_inl hc fun σ hσ => ?_).trans
    (congrArg cls (ContinuousMap.ext fun x => eq_of_support_eq_singleton ?_ hp₀))⟩
  · rw [Finset.image_const (nonempty_of_mem hσ), Finset.union_comm]
    exact insert_mem_susp (mapsFaces_susp_inl σ hσ) (by simp)
  · rw [support_polyMap, Finset.image_const (nonempty_of_mem ((mem_poly ..).1 x.2))]

/-- Attaching a cone over `P` along a class of constant maps gives the union of `K`, an edge and the
suspension of `P`. -/
theorem Att.exists_wedge [Finite π] {γ : Type} {L : PreAbstractSimplicialComplex γ}
    [PathConnectedSpace (Poly K)] {ψ : Cls (Poly P.toPreAbstractSimplicialComplex) (Poly K)}
    {j : Cls (Poly K) (Poly L)} (h : Att P K ψ L j) (hψ : IsNull ψ)
    (hy : ({y} : Finset α) ∈ K) :
    ∃ θ : Cls (Poly (wedge P K y)) (Poly L), IsSimple (wedge P K y) L θ ∧
      θ ⊚ wedgeInr P K y = j := by
  obtain ⟨x₀, -⟩ := id hψ
  obtain ⟨ρ, _, S, v, κ, e, heS, N, hSN, hN, hv, hκ, he, hN', -, hW⟩ :=
    exists_wedge_literal (P := P) h.finite hy (cls (.const _ x₀))
  obtain ⟨θ, h₁, h₂, -⟩ := hW true
  have := pathConnectedSpace_of_isSimple hκ
  have hle : P.toPreAbstractSimplicialComplex.map (e ∘ Sum.inl) ≤ S :=
    map_le_of_mapsFaces ((mapsFaces_of_map_le heS).comp mapsFaces_susp_inl)
  have a := att_coneOn hκ.finite.2 (he.comp Sum.inl_injective) hle hv hN'
  have h₃ : κ ⊚ ψ = cls (polyMap (e ∘ Sum.inl) (mapsFaces_of_map_le hle)) := by
    refine (hψ.comp_left κ).eq ?_
    have h₄ := isNull_susp_inl (P := P).comp_left (cls (polyMap e (mapsFaces_of_map_le heS)))
    rwa [cls_polyMap_comp] at h₄
  rw [← h₃] at a
  obtain ⟨μ, hμ, h₅⟩ := h.simpleUnder hκ a
  obtain ⟨μ', hμ', h₆, -⟩ := hμ.exists_inv
  exact ⟨μ' ⊚ θ, hμ'.comp h₁, by rw [comp_assoc, h₂, ← h₅, comp_comp_eq h₆, one_comp]⟩

/-- **Twisting the suspension.** -/
theorem exists_twist [Finite π] (hK : K.faces.Finite) (hy : ({y} : Finset α) ∈ K)
    [PathConnectedSpace (Poly K)] (u : Cls (Poly (susp' P)) (Poly K)) :
    ∃ α : Cls (Poly (wedge P K y)) (Poly (wedge P K y)), IsSimple (wedge P K y) (wedge P K y) α ∧
      α ⊚ wedgeInr P K y = wedgeInr P K y ∧
      ∀ {Q : Type} [TopologicalSpace Q] [SimplyConnectedSpace Q] (F : Cls (Poly (wedge P K y)) Q),
        F ⊚ wedgeInl P K y = F ⊚ wedgeInr P K y ⊚ u → IsNull (F ⊚ α ⊚ wedgeInl P K y) := by
  obtain ⟨ρ, _, S, v, κ, e, heS, N, hSN, hN, hv, hκ, he, hN', hu, hW⟩ :=
    exists_wedge_literal (P := P) hK hy u
  obtain ⟨ψ₁, h₁, h₂, h₃⟩ := hW true
  obtain ⟨ψ₂, h₄, h₅, h₆⟩ := hW false
  obtain ⟨χ, h₇, h₈, h₉⟩ := h₁.exists_inv
  refine ⟨χ ⊚ ψ₂, h₇.comp h₄, by rw [comp_assoc, h₅, ← h₂, comp_comp_eq h₈, one_comp],
    fun {Q} _ _ F hF => ?_⟩
  obtain ⟨g, hg⟩ := exists_cls (F ⊚ χ)
  have heN : MapsFaces e (susp' P) N := fun s hs => hSN (mapsFaces_of_map_le heS s hs)
  have key := isNull_of_cones (P := P) (g₁ := g.comp (polyMap e heN))
    (g₂ := g.comp (polyMap (replace e v true) (hN true)))
    (g₃ := g.comp (polyMap (replace e v false) (hN false))) (fun x hx => ?_)
    (SimpleHomotopy.cls_eq.1 ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [← cls_comp, hg, ← h₆] at key
    simpa only [comp_assoc] using key
  · refine congrArg g (polyMap_apply_congr _ _ fun w hw => ?_)
    rcases w with a | b | b
    · rfl
    · exact (hx hw).elim
    · rfl
  · have h : cls (polyMap e heN) = cls (polyIncl hSN) ⊚ κ ⊚ u := by
      rw [hu, cls_comp, polyIncl_comp_polyMap]
    rw [← cls_comp, ← cls_comp, h, ← h₃, hg, ← comp_assoc (cls _) κ, ← h₂]
    simp only [comp_assoc]
    rw [comp_comp_eq h₈, comp_comp_eq h₈, one_comp, one_comp, hF]
  · refine congrArg g (.trans (polyMap_apply_congr _ (heN.comp mapsFaces_flip) fun w hw => ?_)
      (DFunLike.congr_fun (polyMap_comp heN mapsFaces_flip) x).symm)
    rcases w with a | b | b
    · rfl
    · exact (hx hw).elim
    · rfl
  · refine congrArg g (polyMap_apply_congr _ _ fun w hw => ?_)
    rcases w with a | b | b
    · rfl
    · rfl
    · exact (hx hw).elim

end Twist

end TopComb.SimpleHomotopy
