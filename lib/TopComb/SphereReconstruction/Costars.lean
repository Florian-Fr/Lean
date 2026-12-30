module

public import TopComb.SphereReconstruction.Main

/-!
# Reconstruction using different shellings for different faces

A single shelling need not allow deletion down to each of its restriction stars.
Instead, a separate order can place each codimension-two star last. In particular,
shellability of the face deletions in codimension two suffices on just one side.
This is a version of the strong shellability argument of Blind–Mani and
Ceballos–Doolittle (arXiv:2206.15461, §3), using the comparison of orientations
in Yang (arXiv:2401.04220, §3).
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*} [Finite V] {G : SimpleGraph V} {𝒮 𝒯 : Set (Set V)}
  {r q : V → ℕ} {S : Set V}

/-- If a star ends one shelling, its vertex set is determined by the ordered graph. -/
theorem Shells.last_star (h : Shells G 𝒮 r) (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (h' : Shells G 𝒯 q) (hS : S ∈ 𝒮)
    (hl : ∀ v ∈ S, ∀ w ∉ S, r w < r v) : S ∈ 𝒯 := by
  obtain ⟨t, ht, hm⟩ := S.toFinite.exists_minimalFor r _ (a.nonempty S hS)
  have hr : Restriction G r t S := by
    refine ⟨ht, Set.ext fun w => ⟨fun hw => ⟨hw.1, ?_⟩, fun hw => ⟨hw.1, ?_⟩⟩⟩
    · have hle := (le_total (r t) (r w)).elim id (hm hw.2)
      exact hle.lt_of_ne (h.1.ne (show G.Adj t w from hw.1).ne)
    · exact by_contra fun hn => (hl _ ht _ hn).asymm hw.2
  obtain ⟨T, hT, ht'⟩ := b.exists_restriction r t
  have sub : T ⊆ S := fun w hw =>
    by_contra fun hn => (hl _ ht _ hn).not_ge (ht'.le (h.transfer a b h') hT _ hw)
  exact (a.eq_of_subset b h hS hr hT ht' sub).symm ▸ hT

/-- It suffices to recover the two-dimensional dual faces, possibly using a
different good order for each. -/
theorem Shells.eq_of_last_two (h : Shells G 𝒮 r) (a : IsStarSystem G 𝒮)
    (b : IsStarSystem G 𝒯) (h' : Shells G 𝒯 q)
    (he : ∀ S ∈ regularPart G 𝒮 2,
      ∃ p, Shells G 𝒮 p ∧ ∀ v ∈ S, ∀ w ∉ S, p w < p v) : 𝒮 = 𝒯 := by
  have sub : 𝒮 ⊆ 𝒯 := by
    intro R hR
    obtain ⟨t, ht, hm⟩ := R.toFinite.exists_minimalFor r _ (a.nonempty R hR)
    apply a.of_common_two b h (h.transfer a b h') hR ht (fun w hw =>
      (le_total _ _).elim id (hm hw))
    intro U hU _
    obtain ⟨_, hp, hlast⟩ := he U hU
    exact hp.last_star a b h' hU.1 hlast
  refine sub.antisymm ?_
  intro T hT
  obtain ⟨v, hv⟩ := b.nonempty T hT
  obtain ⟨R, hR, hvR, heq⟩ := a.frame v (G.neighborSet v ∩ T) inter_subset_left
  exact b.eq_of_frame (sub hR) hT ⟨hvR, hv⟩ heq ▸ hR


/-- Place the given order on the complement first and keep the relative order
of the facets of the star afterwards. -/
theorem Shells.last_of_complement (h : Shells G 𝒮 r) (a : IsStarSystem G 𝒮) (hS : S ∈ 𝒮)
    (hinj : InjOn q Sᶜ)
    (hcomp : ∀ U ∈ 𝒮, ∀ v ∈ U, v ∉ S → ∀ w ∈ U, w ∉ S → q w < q v →
      ∃ x ∈ U, x ∉ S ∧ G.Adj v x ∧ q x < q v) :
    ∃ p, Shells G 𝒮 p ∧ ∀ v ∈ S, ∀ w ∉ S, p w < p v := by
  classical
  let := Fintype.ofFinite V
  let z := Finset.univ.sup q
  have hq (x : V) : q x ≤ z := Finset.le_sup (Finset.mem_univ x)
  let p := fun v => if v ∈ S then z + 1 + r v else q v
  have hl : ∀ v ∈ S, ∀ w ∉ S, p w < p v := by
    intro v hv w hw
    simp only [p, ite_eq_left hv, ite_eq_right hw]
    have := hq w
    omega
  refine ⟨p, ⟨?_, ?_⟩, hl⟩
  · intro v w he
    by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · simp only [p, ite_eq_left hv, ite_eq_left hw, Nat.add_right_inj] at he
        exact h.1 he
      · exact (hl _ hv _ hw).ne' he |>.elim
    · by_cases hw : w ∈ S
      · exact (hl _ hw _ hv).ne he |>.elim
      · exact hinj hv hw (by simpa [p, hv, hw] using he)
  · intro U hU v hv w hw he
    by_cases hvs : v ∈ S
    · by_cases hsub : U ⊆ S
      · obtain ⟨x, hx, ha, ht⟩ := h.2 U hU v hv w hw (by simpa [p, hvs, hsub hw] using he)
        exact ⟨x, hx, ha, by simpa [p, hvs, hsub hx] using ht⟩
      · have hn : ¬ G.neighborSet v ∩ U ⊆ S := fun hh => hsub (a.mono U hU S hS v ⟨hv, hvs⟩ hh)
        obtain ⟨x, ⟨ha, hx⟩, hx'⟩ := Set.not_subset.mp hn
        exact ⟨x, hx, ha, hl _ hvs _ hx'⟩
    · have hws : w ∉ S := fun hh => he.asymm (hl _ hh _ hvs)
      obtain ⟨x, hx, hxs, ha, ht⟩ := hcomp U hU v hv hvs w hw hws (by
        simpa [p, hvs, hws] using he)
      exact ⟨x, hx, ha, by simpa [p, hvs, hxs] using ht⟩


variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ} {n m : ℕ}

/-- A shelling of the deletion supplies the order on the complement. -/
theorem ends_in_star (hK : K.IsShellable n) (a : TwoFacets K n) (σ : Finset ι)
    (hσ : (star (fun v : Facet K n => v.val) σ).Nonempty)
    (hd : (FaceNumbers.faceDeletion K σ).IsShellable n) :
    ∃ p, Shells (facetRidgeGraph K n) (stars (fun v : Facet K n => v.val)) p ∧
      ∀ v : Facet K n, σ ⊆ v.val → ∀ w : Facet K n, ¬ σ ⊆ w.val → p w < p v := by
  classical
  have := finite_facet hK.finite_faces n
  let D := FaceNumbers.faceDeletion K σ
  let F := fun v : Facet K n => v.val
  let S := star F σ
  let inc : Facet D n → Facet K n :=
    fun v => ⟨v.val, (FaceNumbers.mem_faceDeletion.mp v.property.1).1, v.property.2⟩
  let trim (v : Facet K n) (h : v ∉ S) : Facet D n :=
    ⟨v.val, FaceNumbers.mem_faceDeletion.mpr ⟨v.property.1, h⟩, v.property.2⟩
  obtain ⟨r, hr⟩ := exists_shells hK (SimpleGraph.Iso.refl (G := facetRidgeGraph K n))
  obtain ⟨p, hp⟩ := exists_shells hd (SimpleGraph.Iso.refl (G := facetRidgeGraph D n))
  let f (v : Facet K n) := if h : v ∉ S then p (trim v h) else 0
  have hf (v : Facet K n) (h : v ∉ S) : f v = p (trim v h) := by simp [f, h]
  have hh : Shells (facetRidgeGraph K n) (stars F) r := hr
  have ha : IsStarSystem (facetRidgeGraph K n) (stars F) :=
    (a.isFacetGraph SimpleGraph.Iso.refl).isStarSystem
  apply hh.last_of_complement ha (q := f) (show S ∈ stars F from ⟨hσ, σ, rfl⟩)
  · intro v hv w hw he
    rw [hf v hv, hf w hw] at he
    exact congrArg inc (hp.1 he)
  · rintro _ ⟨-, τ, rfl⟩ v hv hv' w hw hw' hlt
    rw [hf v hv', hf w hw'] at hlt
    have h : Shells (facetRidgeGraph D n) (stars (fun u : Facet D n => u.val)) p := hp
    have ht : trim v hv' ∈ star (fun u : Facet D n => u.val) τ := hv
    obtain ⟨x, hx, hax, hxv⟩ := h.2 _ (mem_stars ht) _ ht (trim w hw') hw hlt
    have hn : inc x ∉ S := (FaceNumbers.mem_faceDeletion.mp x.property.1).2
    exact ⟨inc x, hx, hn, hax, by rw [hf _ hn, hf _ hv']; exact hxv⟩


/-- Reconstruction in all dimensions if the first sphere has shellable deletions
of its nonempty codimension-two faces. The second sphere need only be shellable. -/
theorem lifts_of_shellable_deletions (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m)
    (hd : ∀ σ ∈ K, σ.card + 2 = n + 1 → (FaceNumbers.faceDeletion K σ).IsShellable n) :
    Lifts e := by
  have := finite_facet hK.finite_faces n
  have a := twoFacets_of_homeomorph_sphere hK.finite_faces ek
  have b := twoFacets_of_homeomorph_sphere hL.finite_faces el
  let idK : facetRidgeGraph K n ≃g facetRidgeGraph K n := SimpleGraph.Iso.refl
  obtain ⟨r, hr⟩ := exists_shells hK idK
  obtain ⟨q, hq⟩ := exists_shells hL e
  have ha := a.isFacetGraph idK
  refine lifts_of_stars hK hL (FaceNumbers.ne_bot_of_homeomorph_sphere ek)
    (FaceNumbers.ne_bot_of_homeomorph_sphere el) a b e
    (hr.eq_of_last_two ha.isStarSystem (b.isFacetGraph e).isStarSystem hq ?_)
  rintro _ ⟨⟨⟨v, hv⟩, σ, rfl⟩, -, hreg⟩
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r, hr, fun _ _ w hw => (hw (Finset.empty_subset _)).elim⟩
  have hcard := (ha.ncard_neighbors hv).symm.trans (hreg v hv)
  have hm : σ ∈ K := (K.isRelLowerSet_faces v.property.1).2 (mem_star.mp hv) hne
  exact ends_in_star hK a σ ⟨v, hv⟩ (hd σ hm (by omega))

end TopComb.SphereReconstruction
