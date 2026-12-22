module

public import TopComb.Smith.AllCoefficients
public import TopComb.TopObstruction.Cohomological

@[expose] public section

/-!
# Invariant primitives for cocycles with arbitrary abelian coefficients

For a regular action on a simplicial complex, order the vertices of each face by their
distinct orbits. An invariant cocycle on such tuples descends to the orbit complex, where
vanishing of cohomology gives a primitive. Pulling the primitive back gives an invariant
primitive on the original complex. This is the cochain step of Theorem 6.3 of
arXiv:1502.02975 with trivial action on the coefficients.
-/

noncomputable section

open TauCeti AbstractSimplicialComplex

namespace TopComb.TopObstruction

universe u

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (K : AbstractSimplicialComplex ι)
  [Smith.IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  {A : Type u}

omit [Smith.IsRegularAction K G] in
/-- The projection of a tuple ordered by its orbits enumerates a cell of the orbit complex
in increasing order. -/
theorem exists_vertexEmbedding_of_orbit_strictMono {n : ℕ} {x : Fin (n + 1) → ι}
    (hx : FaceTuple (faceSet K) x) (hπ : StrictMono (orbitQuotMk G ∘ x)) :
    ∃ d : RealizationCell (K.quotient G) n, orbitQuotMk G ∘ x = d.vertexEmbedding := by
  classical
  have himg : Finset.univ.image (orbitQuotMk G ∘ x) ∈ K.quotient G := by
    rw [← Finset.image_image]
    exact mem_quotient_iff_image.mpr ⟨_, image_mem_of_faceTuple K hx, rfl⟩
  let d : RealizationCell (K.quotient G) n :=
    ⟨⟨_, himg⟩, by simp [Finset.card_image_of_injective _ hπ.injective]⟩
  refine ⟨d, (hπ.range_inj_of_wellFoundedLT d.strictMono_vertexEmbedding).mp ?_⟩
  have himage : Finset.univ.image (orbitQuotMk G ∘ x) = Finset.univ.image d.vertexEmbedding :=
    by convert d.image_vertexEmbedding.symm
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    congrArg (fun s : Finset (MulAction.orbitRel.Quotient G ι) =>
      (s : Set (MulAction.orbitRel.Quotient G ι))) himage

/-- A cochain with trivial action on the coefficients can be evaluated on the orbit complex
by using any lift of the increasing enumeration of a cell. -/
theorem eq_cellLift_of_invariant {n : ℕ} (c : (Fin (n + 1) → ι) → A)
    (hc : ∀ (g : G) x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      c (fun i => g • x i) = c x)
    {x : Fin (n + 1) → ι} (hx : FaceTuple (faceSet K) x)
    {d : RealizationCell (K.quotient G) n} (hπ : orbitQuotMk G ∘ x = d.vertexEmbedding) :
    c x = c (cellLift K d) := by
  classical
  obtain ⟨g, hg⟩ := exists_smul_eq_of_faceTuple K hx (faceTuple_cellLift K d)
    fun i => by rw [orbitQuotMk_cellLift]; exact congrFun hπ i
  have h := hc g x hx (by rw [hπ]; exact d.strictMono_vertexEmbedding)
  rw [show (fun i => g • x i) = cellLift K d from funext hg] at h
  exact h.symm

/-- **Invariant primitives on tuples ordered by their orbits.** For a regular action of
`G` on `K` and an abelian group `A` with trivial action, if `H^{m+1}(K/G; A) = 0` then every
invariant cocycle on the `(m + 1)`-faces of `K` ordered by their orbits has an invariant
primitive. This applies to the obstruction cocycles in Theorem 6.3 of arXiv:1502.02975. -/
theorem exists_primitive_of_subsingleton [AddCommGroup A] {m : ℕ}
    (hcoh : Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ (ModuleCat.of ℤ A) (m + 1)))
    (c : (Fin (m + 2) → ι) → A)
    (hc : ∀ (g : G) x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      c (fun i => g • x i) = c x)
    (hδ : ∀ x : Fin (m + 3) → ι, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      ∑ j : Fin (m + 3), (-1 : ℤ) ^ j.val • c (x ∘ j.succAbove) = 0) :
    ∃ e : (Fin (m + 1) → ι) → A, (∀ (g : G) x, e (fun i => g • x i) = e x) ∧
      ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
        ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • e (x ∘ j.succAbove) = c x := by
  classical
  let K' := K.quotient G
  let π : ι → MulAction.orbitRel.Quotient G ι := orbitQuotMk G
  let cbar : Smith.RelChain K' ⊥ ℤ (m + 1) →ₗ[ℤ] A :=
    Finsupp.linearCombination ℤ fun d => c (cellLift K d.cell)
  have hcbar : cbar ∘ₗ Smith.RelChain.boundary ℤ (m + 1) = 0 := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    change cbar (Smith.RelChain.boundary ℤ (m + 1) (Finsupp.single d 1)) = 0
    let x := cellLift K d.cell
    have hx := faceTuple_cellLift K d.cell
    have hπ : π ∘ x = d.cell.vertexEmbedding := funext (orbitQuotMk_cellLift K d.cell)
    have hmono : StrictMono (π ∘ x) := by rw [hπ]; exact d.cell.strictMono_vertexEmbedding
    rw [Smith.RelChain.boundary_single, map_sum, ← hδ x hx hmono]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hface : FaceTuple (faceSet K) (x ∘ j.succAbove) :=
      ⟨hx.1.comp (Fin.strictMono_succAbove j).injective, by
        obtain ⟨s, hs, hxs⟩ := hx.2
        exact ⟨s, hs, fun i => hxs _⟩⟩
    have hp : π ∘ (x ∘ j.succAbove) = (d.cell.face j).vertexEmbedding := by
      rw [← Function.comp_assoc, hπ, RealizationCell.vertexEmbedding_face]
    rw [map_zsmul, Smith.RelChain.proj_single_of_notMem (by exact fun h => h.elim),
      eq_cellLift_of_invariant K c hc hface hp]
    simp only [cbar, Finsupp.linearCombination_single, one_smul]
  obtain ⟨b, hb⟩ := (Smith.subsingleton_relCohomology_succ_iff K' ⊥ ℤ (ModuleCat.of ℤ A) m).mp
    hcoh cbar hcbar
  let e := fun x : Fin (m + 1) → ι =>
    b (Smith.RelChain.proj ℤ ⊥ m (OrderedSimplicialChain.tupleChain ℤ (π ∘ x)))
  refine ⟨e, fun g x => ?_, fun x hx hmono => ?_⟩
  · have hπ : (π ∘ fun i => g • x i) = π ∘ x :=
      funext fun i => (Quotient.sound ⟨g, rfl⟩ : orbitQuotMk G (g • x i) = orbitQuotMk G (x i))
    simp only [e, hπ]
  · obtain ⟨d, hd⟩ := exists_vertexEmbedding_of_orbit_strictMono K hx hmono
    change π ∘ x = d.vertexEmbedding at hd
    have h := LinearMap.congr_fun hb (Finsupp.single (⟨d, by exact fun h => h.elim⟩ :
      Smith.RelCell K' ⊥ (m + 1)) 1)
    rw [LinearMap.comp_apply, Smith.RelChain.boundary_single, map_sum] at h
    simp only [cbar, Finsupp.linearCombination_single, one_smul] at h
    rw [eq_cellLift_of_invariant K c hc hx hd, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : π ∘ (x ∘ j.succAbove) = (d.face j).vertexEmbedding := by
      rw [← Function.comp_assoc, hd, RealizationCell.vertexEmbedding_face]
    simp only [e, hp, OrderedSimplicialChain.tupleChain_vertexEmbedding, map_zsmul]

end TopComb.TopObstruction
