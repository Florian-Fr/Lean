module

public import TopComb.ConvexEquipartitions.ModelMapDimension
public import TopComb.ConvexEquipartitions.ModelMapPoints

@[expose] public section

/-!
# Equivariant maps from configuration spaces to `W_n^{⊕(d-1)}` for `n` not a prime power

The configuration space of `n` different points of `ℝ^d` and the complex of its cells, a finite
simplicial complex of dimension at most `(d - 1)(n - 1)` with a free action of the symmetric group,
map to each other equivariantly (`isSrMap_modelMap`, `isSrMap_cellPoint`). Hence an equivariant map
to a space with an action exists for one of them if and only if it exists for the other
(`exists_isSrMap_injective_iff`).

If `n` is not a prime power, Özaydin's existence theorem gives an equivariant map from the complex
to `W_n^{⊕(d-1)} ∖ 0`, and so one from the configuration space. This is the existence half of
Theorem 1.2 of arXiv:1202.5504.

* `exists_isSrMap_injective_Wne`, `exists_isSrMap_injective_SW`: points with coordinates
  `Fin d → ℝ`, target `W_n^{⊕(d-1)} ∖ 0` or its unit sphere;
* `exists_isSrMap_conf_Wne`, `exists_isSrMap_conf_SW`: points of `EuclideanSpace ℝ (Fin d)`.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
* M. Özaydin, *Equivariant maps for the symmetric group*, preprint, University of
  Wisconsin–Madison, 1987.
-/

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-- **The equivariant map from the configuration space to the complex of cells.** -/
theorem isSrMap_modelMap : IsSrMap tupAct AKS.pAct {x : Fin n → Fin d → ℝ | Function.Injective x}
    (Realization (cellComplex d n)) modelMap :=
  ⟨continuousOn_modelMap, fun _ hx => modelMap_mem_realization hx, fun σ x _ => modelMap_tupAct σ x⟩

/-- **The equivariant map from the complex of cells to the configuration space.** -/
theorem isSrMap_cellPoint : IsSrMap AKS.pAct tupAct (Realization (cellComplex d n))
    {x : Fin n → Fin d → ℝ | Function.Injective x} cellPoint :=
  ⟨continuous_cellPoint.continuousOn, fun _ hq => injective_cellPoint hq,
    fun σ q _ => cellPoint_pAct σ q⟩

/-- The configuration space has an equivariant map to `Z` if and only if the complex of its cells
has one. -/
theorem exists_isSrMap_injective_iff {F : Type*} [TopologicalSpace F]
    {actF : Equiv.Perm (Fin n) → F → F} {Z : Set F} :
    (∃ f, IsSrMap tupAct actF {x : Fin n → Fin d → ℝ | Function.Injective x} Z f) ↔
      ∃ f, IsSrMap AKS.pAct actF (Realization (cellComplex d n)) Z f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, hf.comp isSrMap_cellPoint⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, hf.comp isSrMap_modelMap⟩

/-- **Equivariant maps from configuration spaces to `W_n^{⊕(d-1)} ∖ 0`** (the existence half of
Theorem 1.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, arXiv:1202.5504): if `d ≥ 2` and `n ≥ 2` is not a prime power, there is an
`𝔖_n`-map from the space of `n` different points of `ℝ^d` to `W_n^{⊕(d-1)} ∖ 0`. -/
theorem exists_isSrMap_injective_Wne (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d) :
    ∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f := by
  obtain ⟨f, hfc, hfW, hfe⟩ := AKS.exists_srMap_Wne_of_card_le hn hnp (d := d - 1) (by omega)
    (freeCx_cellComplex (d := d) (n := n))
    (fun c hc u hu σ hσ => smul_eq_of_mem_cellComplex hc hu hσ)
    fun c hc => card_le_of_mem_cellComplex hc
  exact exists_isSrMap_injective_iff.2 ⟨f, hfc, fun p hp => hfW p hp, hfe⟩

/-- **Equivariant maps from configuration spaces to the sphere of `W_n^{⊕(d-1)}`** (the existence
half of Theorem 1.2 of arXiv:1202.5504): if `d ≥ 2` and `n ≥ 2` is not a prime power, there is an
`𝔖_n`-map from the space of `n` different points of `ℝ^d` to `S(W_n^{⊕(d-1)})`. -/
theorem exists_isSrMap_injective_SW (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d) :
    ∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f :=
  exists_srMap_SW_iff.2 (exists_isSrMap_injective_Wne hn hnp hd)

/-- The coordinates of the points of `EuclideanSpace ℝ (Fin d)` give an equivariant map from the
configuration space `Conf n d` to the space of injective maps `Fin n → Fin d → ℝ`. -/
theorem isSrMap_conf_coordinates : IsSrMap tupAct tupAct
    {x : Configuration.Tuple n d | Function.Injective x}
    {x : Fin n → Fin d → ℝ | Function.Injective x} fun x a => (x a).ofLp :=
  ⟨by fun_prop, fun _ hx => (WithLp.ofLp_injective 2).comp hx, fun _ _ _ => rfl⟩

/-- **Equivariant maps from configuration spaces to `W_n^{⊕(d-1)} ∖ 0`** (the existence half of
Theorem 1.2 of arXiv:1202.5504), for points of the Euclidean space. -/
theorem exists_isSrMap_conf_Wne (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d) :
    ∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f := by
  obtain ⟨f, hf⟩ := exists_isSrMap_injective_Wne hn hnp hd
  exact ⟨_, hf.comp isSrMap_conf_coordinates⟩

/-- **Equivariant maps from configuration spaces to the sphere of `W_n^{⊕(d-1)}`** (the existence
half of Theorem 1.2 of arXiv:1202.5504), for points of the Euclidean space. -/
theorem exists_isSrMap_conf_SW (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d) :
    ∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f :=
  exists_srMap_SW_iff.2 (exists_isSrMap_conf_Wne hn hnp hd)

/-- The equivariant map as a continuous map on the space `Conf n d`. -/
theorem exists_continuousMap_conf_Wne (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) (hd : 2 ≤ d) :
    ∃ f : C(Configuration.Conf n d, Fin n → Fin (d - 1) → ℝ), (∀ x, f x ∈ Wne n (d - 1)) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (x y : Configuration.Conf n d),
        y.1 = tupAct σ x.1 → f y = tupAct σ (f x) := by
  obtain ⟨f, hfc, hfW, hfe⟩ := exists_isSrMap_conf_Wne hn hnp hd
  refine ⟨⟨fun x => f x.1, continuousOn_iff_continuous_domRestrict.1 hfc⟩, fun x => hfW x.2,
    fun σ x y h => ?_⟩
  change f y.1 = tupAct σ (f x.1)
  rw [h, hfe σ x.1 x.2]

end TopComb.ConvexEquipartitions
