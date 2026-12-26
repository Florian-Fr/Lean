module

public import TopComb.SimpleHomotopyTypes.AttachedCells

/-!
# Reversing the orientation of an attached cell

* `TopComb.SimpleHomotopy.exists_flip_comp`: the exchange of the two suspension points of the
  suspension of a sphere is the negative of the class of the identity;
* `TopComb.SimpleHomotopy.Att.neg`: attaching a cell along `ψ` and along `-ψ` give the same result.

For the first statement consider the union `Θ` of three cones `a`, `b`, `c` over the sphere `P`, and
the maps `x`, `y`, `z` from the suspension of `P` to `|Θ|` given by the pairs of cones `(a, b)`,
`(a, c)` and `(b, c)`. After attaching cells along `x` and `y` the map `z` becomes null, so
`z = αx + βy`. The three maps `Θ → ΣP` that identify two of the cones show that `α + β = 0` and
`β = 1`, and that `α` is the degree of the exchange.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

section Suspension

variable {π : Type} [DecidableEq π] {P : AbstractSimplicialComplex π}

theorem mapsFaces_susp_map (h : Bool → Bool) :
    MapsFaces (Sum.map id h : π ⊕ Bool → π ⊕ Bool) (susp' P) (susp' P) := fun s hs => by
  have h₁ : (s.image (Sum.map id h)).toLeft = s.toLeft := by ext; simp
  refine ⟨hs.1.image _, h₁ ▸ hs.2.1, fun b hb b' hb' => ?_⟩
  have h₂ : ∀ b, b ∈ (s.image (Sum.map id h)).toRight → ∃ c ∈ s.toRight, h c = b := fun b hb => by
    simpa using hb
  obtain ⟨c, hc, rfl⟩ := h₂ b hb
  obtain ⟨c', hc', rfl⟩ := h₂ b' hb'
  rw [hs.2.2 c hc c' hc']

variable (P) in
/-- The class of the map of the suspension given by a map of the suspension points. -/
def suspMap (h : Bool → Bool) : Cls (Poly (susp' P)) (Poly (susp' P)) :=
  cls (polyMap _ (mapsFaces_susp_map h))

theorem suspMap_id : suspMap P id = one _ := by
  refine congrArg cls (ContinuousMap.ext fun x => poly_ext ?_)
  rw [polyMap_val, Sum.map_id_id, Finsupp.mapDomain_id]
  rfl

theorem isNull_suspMap [Finite π] {h : Bool → Bool} (hh : h true = h false) :
    IsNull (suspMap P h) := by
  have hc : MapsFaces (fun _ : π ⊕ Bool => (.inr (h true) : π ⊕ Bool)) (susp' P) (susp' P) :=
    fun s hs => by
      rw [Finset.image_const (nonempty_of_mem hs)]
      exact (susp P).singleton_mem _
  obtain ⟨p₀, hp₀⟩ := exists_support_eq (S := susp' P) ((susp P).singleton_mem (.inr (h true)))
  refine ⟨p₀, (cls_polyMap_eq (Set.toFinite _) (mapsFaces_susp_map h) hc fun σ hσ => ?_).trans
    (congrArg cls (ContinuousMap.ext fun x => eq_of_support_eq_singleton ?_ hp₀))⟩
  · rw [Finset.image_const (nonempty_of_mem hσ), Finset.union_comm]
    refine insert_mem_susp (mapsFaces_susp_map h σ hσ) fun h' => ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h'
    rcases x with x | x | x
    · cases hx
    · exact Bool.not_ne_self _ ((Sum.inr_injective hx).symm.trans hh.symm)
    · exact Bool.not_ne_self _ (Sum.inr_injective hx).symm
  · rw [support_polyMap, Finset.image_const (nonempty_of_mem ((mem_poly ..).1 x.2))]

end Suspension

attribute [local instance] sphGroup

variable {n : ℕ}

/-- The vertices of the boundary of an `m`-dimensional simplex. -/
abbrev SphVertex (m : ℕ) : Type :=
  {a : Fin (m + 1) // ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ}

/-- **The exchange of the suspension points** is the negative of the identity. -/
theorem suspMap_not_comp (c : Cls (SphPoly (n + 3)) (Poly (susp' (Sph (n + 2)))))
    [SimplyConnectedSpace (Poly (susp' (Sph (n + 2))))]
    (c' : Cls (Poly (susp' (Sph (n + 2)))) (SphPoly (n + 3))) (hc : c ⊚ c' = one _) :
    suspMap (Sph (n + 2)) not ⊚ c = -c := by
  classical
  let P := Sph (n + 2)
  let l : SphVertex (n + 2) ⊕ Bool → (SphVertex (n + 2) ⊕ Bool) ⊕ Unit := Sum.inl
  have hl : Function.Injective l := Sum.inl_injective
  let v : (SphVertex (n + 2) ⊕ Bool) ⊕ Unit := .inr ()
  let S := (susp' P).map l
  let N := S ⊔ coneOn (P.toPreAbstractSimplicialComplex.map (l ∘ Sum.inl)) v
  have hN : ∀ b, S ⊔ (susp' P).map (replace l v b) = N := fun b => sup_map_replace le_rfl b
  have hg₁ : MapsFaces l (susp' P) N := mapsFaces_of_map_le le_sup_left
  have hg : ∀ b, MapsFaces (replace l v b) (susp' P) N := fun b =>
    mapsFaces_of_map_le (hN b ▸ le_sup_right)
  have hv : ({v} : Finset _) ∉ S := fun h => by
    obtain ⟨s, hs, h⟩ := mem_map_iff.1 h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_singleton_self v)
    exact Sum.inl_ne_inr hx
  have hS : S.faces.Finite := finite_faces_map finite_susp l
  have : SimplyConnectedSpace (Poly S) :=
    (relabelHomeomorph (susp' P) ⟨l, hl⟩).symm.toHomotopyEquiv.simplyConnectedSpace
  have hPS : P.toPreAbstractSimplicialComplex.map (l ∘ Sum.inl) ≤ S :=
    map_le_of_mapsFaces ((mapsFaces_map l _).comp mapsFaces_susp_inl)
  have a₀ := att_coneOn hS (hl.comp Sum.inl_injective) hPS hv (L := N) rfl
  have : SimplyConnectedSpace (Poly N) := a₀.simplyConnectedSpace (by omega)
  let x := cls (polyMap l hg₁) ⊚ c
  let y := cls (polyMap _ (hg true)) ⊚ c
  let z := cls (polyMap _ (hg false)) ⊚ c
  obtain ⟨_, N₁, j₁, h₁⟩ := exists_att (T := Sph (n + 3)) a₀.finite_right x
  have : SimplyConnectedSpace (Poly N₁) := h₁.simplyConnectedSpace (by omega)
  obtain ⟨_, N₂, j₂, h₂⟩ := exists_att (T := Sph (n + 3)) h₁.finite_right (j₁ ⊚ y)
  have : SimplyConnectedSpace (Poly N₂) := h₂.simplyConnectedSpace (by omega)
  have hx : IsNull (j₂ ⊚ j₁ ⊚ x) := h₁.isNull_comp.comp_left j₂
  have hy : IsNull (j₂ ⊚ j₁ ⊚ y) := h₂.isNull_comp
  -- the third map is null after attaching the two cells
  have hz : IsNull (j₂ ⊚ j₁ ⊚ z) := by
    obtain ⟨g, hg'⟩ := exists_cls (j₂ ⊚ j₁)
    have hc₁ : ∀ θ : Cls (Poly (susp' P)) (Poly N), IsNull (j₂ ⊚ j₁ ⊚ θ ⊚ c) →
        IsNull (cls g ⊚ θ) := fun θ hθ => by
      have := hθ.comp_right c'
      rwa [comp_assoc, comp_assoc, comp_assoc, hc, comp_one, ← comp_assoc, ← hg'] at this
    have key := isNull_of_cones (P := P) (g₁ := g.comp (polyMap l hg₁))
      (g₂ := g.comp (polyMap (replace l v true) (hg true)))
      (g₃ := g.comp (polyMap (replace l v false) (hg false))) (fun x hx => ?_)
      (SimpleHomotopy.cls_eq.1 ((hc₁ _ hx).eq (hc₁ _ hy))) (fun x hx => ?_) (fun x hx => ?_)
    · have := key.comp_right c
      rwa [← cls_comp, hg', comp_assoc, comp_assoc] at this
    · refine congrArg g (polyMap_apply_congr _ _ fun w hw => ?_)
      rcases w with a | b | b
      · rfl
      · exact (hx hw).elim
      · rfl
    · refine congrArg g (.trans (polyMap_apply_congr _ (hg₁.comp mapsFaces_flip) fun w hw => ?_)
        (DFunLike.congr_fun (polyMap_comp hg₁ mapsFaces_flip) x).symm)
      rcases w with a | b | b
      · rfl
      · exact (hx hw).elim
      · rfl
    · refine congrArg g (polyMap_apply_congr _ _ fun w hw => ?_)
      rcases w with a | b | b
      · rfl
      · rfl
      · exact (hx hw).elim
  obtain ⟨β, hβ⟩ := h₂.exists_eq_zsmul hz
  obtain ⟨α, hα⟩ := h₁.exists_eq_zsmul (x := z - β • y) (eq_zero_iff_isNull.1 (by
    rw [sub_eq_add_neg, comp_add, comp_neg, comp_zsmul, hβ, add_neg_cancel]))
  have hz' : z = α • x + β • y := by rw [← hα, sub_add_cancel]
  -- the three maps to the suspension
  have fold : ∀ (h : Bool → Bool) (b : Bool), ∃ F : Cls (Poly N) (Poly (susp' P)),
      F ⊚ x = suspMap P h ⊚ c ∧ F ⊚ y = suspMap P (fun a => if a then h true else b) ⊚ c ∧
        F ⊚ z = suspMap P (fun a => if a then h false else b) ⊚ c := fun h b => by
    let F := Sum.elim (Sum.map id h : SphVertex (n + 2) ⊕ Bool → SphVertex (n + 2) ⊕ Bool)
      fun _ : Unit => .inr b
    have hF : ∀ d, F ∘ replace l v d = Sum.map id fun a => if a then h d else b := fun d => by
      funext w
      rcases w with w | w | w <;> rfl
    have hFN : MapsFaces F N (susp' P) := by
      rw [← hN true]
      rintro s (hs | hs)
      · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
        rw [Finset.image_image]
        exact mapsFaces_susp_map h t ht
      · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
        rw [Finset.image_image, hF]
        exact mapsFaces_susp_map _ t ht
    have hF' : ∀ d, cls (polyMap F hFN) ⊚ cls (polyMap _ (hg d)) =
        suspMap P fun a => if a then h d else b := fun d => by
      rw [cls_polyMap_comp]
      exact congrArg cls (polyMap_congr _ _ fun w _ => congrFun (hF d) w)
    refine ⟨cls (polyMap F hFN), ?_, ?_, ?_⟩
    · rw [← comp_assoc, cls_polyMap_comp]
      rfl
    · rw [← comp_assoc, hF']
    · rw [← comp_assoc, hF']
  have hnull : ∀ h : Bool → Bool, h true = h false → suspMap P h ⊚ c = 0 := fun h hh =>
    eq_zero_iff_isNull.2 ((isNull_suspMap hh).comp_right c)
  have hid : ∀ h : Bool → Bool, h true = true → h false = false → suspMap P h ⊚ c = c :=
    fun h ht hf => by
      rw [show h = id from funext fun a => by cases a <;> assumption, suspMap_id, one_comp]
  have ap : ∀ F : Cls (Poly N) (Poly (susp' P)), F ⊚ z = α • F ⊚ x + β • F ⊚ y := fun F => by
    rw [hz', comp_add, comp_zsmul, comp_zsmul]
  obtain ⟨F₁, h₁₁, h₁₂, h₁₃⟩ := fold id false
  obtain ⟨F₂, h₂₁, h₂₂, h₂₃⟩ := fold id true
  obtain ⟨F₃, h₃₁, h₃₂, h₃₃⟩ := fold (fun _ => true) false
  have e₁ := ap F₁
  have e₂ := ap F₂
  have e₃ := ap F₃
  rw [h₁₁, h₁₂, h₁₃, hnull (fun a => if a then id false else false) rfl, hid id rfl rfl,
    hid (fun a => if a then id true else false) rfl rfl] at e₁
  rw [h₂₁, h₂₂, h₂₃, hnull (fun a => if a then id true else true) rfl, hid id rfl rfl, smul_zero,
    add_zero] at e₂
  rw [h₃₁, h₃₂, h₃₃, hnull (fun _ => true) rfl, hid (fun a => if a then true else false) rfl rfl,
    smul_zero, zero_add] at e₃
  have e₄ : (fun a : Bool => if a = true then id false else true) = not := by
    funext a
    cases a <;> rfl
  rw [e₄] at e₂
  rw [← e₃] at e₁
  rw [e₂]
  exact eq_neg_of_add_eq_zero_left e₁.symm

/-- **Attaching a cell along the negative of a class.** -/
theorem Att.neg {α γ : Type} {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex γ} [SimplyConnectedSpace (Poly K)]
    {ψ : Cls (SphPoly (n + 3)) (Poly K)} {j : Cls (Poly K) (Poly L)}
    (h : Att (Sph (n + 3)) K ψ L j) : Att (Sph (n + 3)) K (-ψ) L j := by
  classical
  obtain ⟨c, c', h₁, h₂, h₃⟩ := exists_sph_susp (n := n + 2)
  have : SimplyConnectedSpace (Poly (susp' (Sph (n + 2)))) := by
    obtain ⟨e, -⟩ := IsEquiv.nonempty ⟨c, h₂, h₁⟩
    exact e.simplyConnectedSpace
  have hK := h.finite
  have h₄ : ψ = (ψ ⊚ c') ⊚ c := by rw [comp_assoc, h₁, comp_one]
  have h₅ : -ψ = ((ψ ⊚ c') ⊚ suspMap (Sph (n + 2)) not) ⊚ c := by
    rw [comp_assoc, suspMap_not_comp c c' h₂, comp_neg, ← h₄]
  rw [h₅, ← h₃ hK]
  rw [h₄, ← h₃ hK] at h
  exact (att_iff_of_automorphism (Function.Injective.sumMap Function.injective_id
    fun a b h => Bool.not_inj h) (mapsFaces_susp_map not) hK).1 h

end TopComb.SimpleHomotopy
