module

public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.Extension.Prod

/-!
# Unions of closed cofibrations

A subset `A` of a space `X` is a cofibration if it has the homotopy extension property
(`TauCeti.HasHomotopyExtensionProperty`).

* `TopComb.hasHomotopyExtensionProperty_preimage_val`: if `A ⊆ B` are closed cofibrations in `X`,
  then `A` is a cofibration in `B`.
* `TopComb.hasHomotopyExtensionProperty_union`: if `A`, `B` and `A ∩ B` are closed cofibrations in
  `X`, so is `A ∪ B` (Lillig's union theorem).
* `TopComb.hasHomotopyExtensionProperty_biUnion`: the union of finitely many closed sets is a
  cofibration if all their nonempty finite intersections are.

No separation property of `X` is assumed.

## References

* A. Strøm, *Note on cofibrations*, Math. Scand. 19 (1966), 11–14, for the first statement.
* J. Lillig, *A union theorem for cofibrations*, Arch. Math. 24 (1973), 410–415; the proof is that
  of T. tom Dieck, *Algebraic Topology*, EMS 2008, Section 5.4.
-/

public section

open Set TauCeti unitInterval

universe u

namespace TopComb

variable {X : Type u} [TopologicalSpace X] {A B : Set X}

section Restrict

/-- The largest value of the control function of `B` along the deformation of `A`. -/
private noncomputable def maxControl (M : NDRPair A) (N : NDRPair B) (x : X) : ℝ :=
  sSup ((fun t : I => (N.control (M.deformation (t, x)) : ℝ)) '' univ)

private theorem continuous_maxControl (M : NDRPair A) (N : NDRPair B) :
    Continuous (maxControl M N) :=
  isCompact_univ.continuous_sSup (f := fun x (t : I) => (N.control (M.deformation (t, x)) : ℝ))
    (by simp only [Function.HasUncurry.uncurry, id]; fun_prop)

private theorem le_maxControl (M : NDRPair A) (N : NDRPair B) (t : I) (x : X) :
    (N.control (M.deformation (t, x)) : ℝ) ≤ maxControl M N x :=
  le_csSup ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (N.control _).2.2⟩ ⟨t, mem_univ _, rfl⟩

private theorem maxControl_of_mem (M : NDRPair A) (N : NDRPair B) (h : A ⊆ B) {x : X}
    (hx : x ∈ A) : maxControl M N x = 0 := by
  have : (fun t : I => (N.control (M.deformation (t, x)) : ℝ)) = fun _ => 0 := by
    ext t
    rw [M.deformation_of_mem t hx, (N.control_eq_zero_iff x).2 (h hx), Icc.coe_zero]
  rw [maxControl, this, image_univ, range_const, csSup_singleton]

/-- The deformation of `A` in `X` is slowed down until it stays near `B` and is then pushed
into `B`. -/
private noncomputable def slowed (M : NDRPair A) (N : NDRPair B) (p : I × X) : X :=
  M.deformation (p.1 * projIcc 0 1 zero_le_one (2 - 4 * maxControl M N p.2), p.2)

private theorem continuous_slowed (M : NDRPair A) (N : NDRPair B) : Continuous (slowed M N) := by
  have h := continuous_maxControl M N
  unfold slowed
  fun_prop

private theorem control_slowed_lt (M : NDRPair A) (N : NDRPair B) {p : I × X} (hp : p.2 ∈ B) :
    N.control (slowed M N p) < 1 := by
  rcases le_or_gt (2 - 4 * maxControl M N p.2) 0 with h | h
  · rw [slowed, projIcc_of_le_left _ h]
    have h0 : p.1 * (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 := by
      ext
      simp
    rw [h0, M.deformation_zero, (N.control_eq_zero_iff _).2 hp]
    exact zero_lt_one
  · exact (Subtype.coe_lt_coe (α := ℝ)).1
      ((le_maxControl M N _ _).trans_lt (by rw [Icc.coe_one]; linarith))

/-- NDR data for `A` in `B`, for NDR pairs `A ⊆ B` in `X`. -/
private noncomputable def ndrPairOfSubset (M : NDRPair A) (N : NDRPair B) (h : A ⊆ B) :
    NDRPair (Subtype.val ⁻¹' A : Set B) where
  control := ⟨fun b => max (M.control b) (projIcc 0 1 zero_le_one (4 * maxControl M N b)), by
    have := continuous_maxControl M N
    fun_prop⟩
  control_eq_zero_iff b := by
    refine Iff.trans ⟨fun h0 => le_antisymm ((le_max_left _ _).trans h0.le) bot_le, fun h0 => ?_⟩
      (M.control_eq_zero_iff (b : X))
    have h1 := maxControl_of_mem M N h ((M.control_eq_zero_iff (b : X)).1 h0)
    change max (M.control b) (projIcc 0 1 zero_le_one (4 * maxControl M N b)) = 0
    rw [h0, h1, mul_zero, projIcc_left]
    exact max_self _
  deformation := ⟨fun p => ⟨N.deformation (1, slowed M N (p.1, p.2)),
    N.deformation_one_mem (control_slowed_lt M N p.2.2)⟩, by
      have := continuous_slowed M N
      fun_prop⟩
  deformation_zero b := Subtype.ext <| by
    have h0 : slowed M N (0, b) = b := by
      rw [slowed, show (0 : I) * _ = 0 from zero_mul _, M.deformation_zero]
    exact (congrArg _ (congrArg _ h0)).trans (N.deformation_of_mem _ b.2)
  deformation_of_mem t b hb := Subtype.ext <| by
    have h0 : slowed M N (t, b) = b := M.deformation_of_mem _ hb
    exact (congrArg _ (congrArg _ h0)).trans (N.deformation_of_mem _ b.2)
  deformation_one_mem {b} hb := by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hb
    have h3 : 4 * maxControl M N b < 1 := by
      by_contra h4
      rw [projIcc_of_right_le _ (not_lt.1 h4)] at h2
      exact lt_irrefl _ h2
    have h0 : slowed M N (1, b) ∈ A := by
      rw [slowed, projIcc_of_right_le _ (by linarith), show (1 : I) * _ = _ from one_mul _]
      exact M.deformation_one_mem h1
    change N.deformation (1, slowed M N (1, b)) ∈ A
    rwa [N.deformation_of_mem 1 (h h0)]

/-- **Restriction to a larger cofibration.** If `A ⊆ B` are closed subsets of `X` with the homotopy
extension property in `X`, then `A` has the homotopy extension property in `B`. -/
theorem hasHomotopyExtensionProperty_preimage_val (h : A ⊆ B) (hAc : IsClosed A)
    (hA : HasHomotopyExtensionProperty A) (hBc : IsClosed B)
    (hB : HasHomotopyExtensionProperty B) :
    HasHomotopyExtensionProperty (Subtype.val ⁻¹' A : Set B) := by
  obtain ⟨M⟩ := nonempty_ndrPair_iff.2 ⟨hAc, hA⟩
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨hBc, hB⟩
  exact (ndrPairOfSubset M N h).hasHomotopyExtensionProperty

end Restrict

section Union

/-- The coordinate that is `0` on `A` and `1` on `B`, outside of `A ∩ B`. -/
private noncomputable def switch (M : NDRPair A) (N : NDRPair B) (x : X) : I :=
  projIcc 0 1 zero_le_one ((M.control x : ℝ) / (M.control x + N.control x))

private theorem switch_left (M : NDRPair A) (N : NDRPair B) {x : X} (hx : x ∈ A) :
    switch M N x = 0 := by
  rw [switch, (M.control_eq_zero_iff x).2 hx, Icc.coe_zero, zero_div]
  exact projIcc_left zero_le_one

private theorem switch_right (M : NDRPair A) (N : NDRPair B) {x : X} (hx : x ∈ B) (hA : x ∉ A) :
    switch M N x = 1 := by
  have h : (M.control x : ℝ) ≠ 0 := fun h => hA ((M.control_eq_zero_iff x).1 (Subtype.ext h))
  rw [switch, (N.control_eq_zero_iff x).2 hx, Icc.coe_zero, add_zero, div_self h]
  exact projIcc_right zero_le_one

private theorem continuousAt_switch (M : NDRPair A) (N : NDRPair B) {x : X} (hx : x ∉ A ∩ B) :
    ContinuousAt (switch M N) x := by
  have h : (M.control x : ℝ) + N.control x ≠ 0 := fun h => hx <| by
    have h1 := (M.control x).2.1
    have h2 := (N.control x).2.1
    exact ⟨(M.control_eq_zero_iff x).1 (Subtype.ext (by rw [Icc.coe_zero]; linarith)),
      (N.control_eq_zero_iff x).1 (Subtype.ext (by rw [Icc.coe_zero]; linarith))⟩
  exact continuous_projIcc.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) h)

/-- **Lillig's union theorem.** If `A`, `B` and `A ∩ B` are closed subsets of `X` with the homotopy
extension property, then so is `A ∪ B`. -/
theorem hasHomotopyExtensionProperty_union (hAc : IsClosed A) (hBc : IsClosed B)
    (hA : HasHomotopyExtensionProperty A) (hB : HasHomotopyExtensionProperty B)
    (hAB : HasHomotopyExtensionProperty (A ∩ B)) : HasHomotopyExtensionProperty (A ∪ B) := by
  classical
  obtain ⟨M⟩ := nonempty_ndrPair_iff.2 ⟨hAc, hA⟩
  obtain ⟨N⟩ := nonempty_ndrPair_iff.2 ⟨hBc, hB⟩
  refine hasHomotopyExtensionProperty_iff.2 fun {Z} _ f H hH => ?_
  -- extend the homotopy from `A` and from `B`
  obtain ⟨K, hK₀, hK⟩ := hA.exists_extension f
    (H.comp ⟨fun p => (p.1, ⟨p.2, Or.inl p.2.2⟩), by fun_prop⟩) fun a => hH ⟨a, Or.inl a.2⟩
  obtain ⟨L, hL₀, hL⟩ := hB.exists_extension f
    (H.comp ⟨fun p => (p.1, ⟨p.2, Or.inr p.2.2⟩), by fun_prop⟩) fun a => hH ⟨a, Or.inr a.2⟩
  have hKL : ∀ t x, x ∈ A ∩ B → K (t, x) = L (t, x) := fun t x hx =>
    (hK t ⟨x, hx.1⟩).trans (hL t ⟨x, hx.2⟩).symm
  -- the two extensions are connected by a family that is constant over `A ∩ B`
  let E : Set (I × X) := ({0, 1} : Set I) ×ˢ (univ : Set X) ∪ univ ×ˢ (A ∩ B)
  let F : I × E → Z := fun p => if p.2.1.1 = 1 then L (p.1, p.2.1.2) else K (p.1, p.2.1.2)
  have hF₁ : ∀ p : I × E, p.2.1.1 = 1 → F p = L (p.1, p.2.1.2) := fun p hp => ite_eq_left hp
  have hF₀ : ∀ p : I × E, p.2.1.1 = 0 ∨ p.2.1.2 ∈ A ∩ B → F p = K (p.1, p.2.1.2) := by
    rintro p (hp | hp)
    · exact ite_eq_right (by rw [hp]; exact zero_ne_one)
    · by_cases h1 : p.2.1.1 = 1
      · rw [hF₁ p h1, hKL _ _ hp]
      · exact ite_eq_right h1
  have hF : Continuous F := by
    have hc₁ : IsClosed {p : I × E | p.2.1.1 = 1} := isClosed_eq (by fun_prop) continuous_const
    have hc₀ : IsClosed {p : I × E | p.2.1.1 = 0 ∨ p.2.1.2 ∈ A ∩ B} :=
      (isClosed_eq (by fun_prop) continuous_const).union
        ((hAc.inter hBc).preimage (by fun_prop : Continuous fun p : I × E => p.2.1.2))
    have hun : {p : I × E | p.2.1.1 = 1} ∪ {p : I × E | p.2.1.1 = 0 ∨ p.2.1.2 ∈ A ∩ B} = univ := by
      refine eq_univ_of_forall fun p => ?_
      rcases p.2.2 with h | h
      · rcases h.1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact Or.inr (Or.inr h.2)
    rw [← continuousOn_univ, ← hun]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hc₁ hc₀
    · exact (by fun_prop : Continuous fun p : I × E => L (p.1, p.2.1.2)).continuousOn.congr hF₁
    · exact (by fun_prop : Continuous fun p : I × E => K (p.1, p.2.1.2)).continuousOn.congr hF₀
  obtain ⟨G, hG₀, hG⟩ := (hAB.zero_one_prod_univ_union_univ_prod (hAc.inter hBc)).exists_extension
    (f.comp ⟨Prod.snd, continuous_snd⟩) ⟨F, hF⟩ fun e => by
      change (if _ then L (0, _) else K (0, _)) = f _
      rw [hK₀, hL₀, ite_self]
      rfl
  have hGK : ∀ t (s : I) x, s = 0 ∨ x ∈ A ∩ B → G (t, (s, x)) = K (t, x) := fun t s x h =>
    (hG t ⟨(s, x), h.imp (fun h => ⟨Or.inl h, mem_univ _⟩) fun h => ⟨mem_univ _, h⟩⟩).trans
      (hF₀ (t, _) h)
  have hGL : ∀ t x, G (t, (1, x)) = L (t, x) := fun t x =>
    (hG t ⟨(1, x), Or.inl ⟨Or.inr rfl, mem_univ _⟩⟩).trans (hF₁ (t, _) rfl)
  refine ⟨⟨fun p => G (p.1, (switch M N p.2, p.2)), ?_⟩, fun x => hG₀ _, fun t a => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : x ∈ A ∩ B
    · -- near `A ∩ B` the family is almost constant
      let c : C(I × X, C(I, Z)) := ContinuousMap.curry
        (G.comp ⟨fun q : (I × X) × I => (q.1.1, (q.2, q.1.2)), by fun_prop⟩)
      have hc : ∀ p s, c p s = G (p.1, (s, p.2)) := fun _ _ => rfl
      refine Filter.tendsto_def.2 fun W hW => ?_
      obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.1 hW
      have hcV : c (t, x) ∈ {g : C(I, Z) | MapsTo g univ V} := fun s _ => by
        rw [hc, hGK t s x (Or.inr hx), ← hGK t (switch M N x) x (Or.inr hx)]
        exact hxV
      filter_upwards [((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).preimage
        c.continuous).mem_nhds hcV] with p hp
      exact hVW (hp (mem_univ (switch M N p.2)))
    · have := continuousAt_switch M N hx
      exact G.continuous.continuousAt.comp (continuousAt_fst.prodMk
        (ContinuousAt.prodMk (this.comp_of_eq continuousAt_snd rfl) continuousAt_snd))
  · change G (t, (switch M N a, a)) = H (t, a)
    by_cases ha : (a : X) ∈ A
    · rw [switch_left M N ha, hGK t 0 a (Or.inl rfl)]
      exact hK t ⟨a, ha⟩
    · have hb : (a : X) ∈ B := a.2.resolve_left ha
      rw [switch_right M N hb ha, hGL]
      exact hL t ⟨a, hb⟩

/-- **The union of finitely many closed cofibrations.** If the sets `A i` are closed and the
intersections `⋂ i ∈ J, A i` over nonempty finite sets `J ⊆ s` have the homotopy extension
property, then so has `⋃ i ∈ s, A i`. -/
theorem hasHomotopyExtensionProperty_biUnion {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (hc : ∀ i ∈ s, IsClosed (A i))
    (hA : ∀ J ⊆ s, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i)) :
    HasHomotopyExtensionProperty (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using hasHomotopyExtensionProperty_empty
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert]
    have hsa := Finset.subset_insert a s
    refine hasHomotopyExtensionProperty_union (hc a (Finset.mem_insert_self a s))
      (s.finite_toSet.isClosed_biUnion fun i hi => hc i (hsa hi)) ?_
      (ih A (fun i hi => hc i (hsa hi)) fun J hJ => hA J (hJ.trans hsa)) ?_
    · simpa using hA {a} (by simp) (Finset.singleton_nonempty a)
    · rw [inter_iUnion₂]
      refine ih (fun i => A a ∩ A i)
        (fun i hi => (hc a (Finset.mem_insert_self a s)).inter (hc i (hsa hi))) fun J hJ hne => ?_
      have := hA (insert a J) (Finset.insert_subset_insert a hJ) (Finset.insert_nonempty a J)
      rw [Finset.set_biInter_insert] at this
      convert this using 1
      ext x
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h => ⟨(h _ hne.choose_spec).1, fun i hi => (h i hi).2⟩,
        fun h i hi => ⟨h.1, h.2 i hi⟩⟩

end Union

end TopComb
