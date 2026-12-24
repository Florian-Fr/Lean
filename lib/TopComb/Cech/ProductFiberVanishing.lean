module

public import TopComb.Cech.ProductFiberNerve
public import TopComb.Cech.Tautness
public import TopComb.Cech.Excision

@[expose] public section

/-!
# Vanishing of the Čech cohomology of `(X × Y, X × B)`

Let `X` and `Y` be compact and `B ⊆ Y`. If `Ȟⁱ(Y, B; M) = 0` for `i < n`, then
`Ȟⁱ(X × Y, X × B; M) = 0` for `i < n` (`Cech.subsingleton_cohomology_prod`). This is the form of
the Vietoris–Begle theorem for the projection `X × Y → X` used for Bredon, *Introduction to
Compact Transformation Groups*, Corollary III.7.15 (p. 147).

**Proof.** On the nerves of the product coverings `𝒰 × 𝒱`, which are cofinal
(`Cech.GCovering.exists_prodCovering_refines`), with `𝒰` finite. For a subcomplex `P` of `K(𝒰)`
every class of `Hⁱ(P ⊠ K(𝒱), P ⊠ K(𝒱|B))`, `i < n`, vanishes on a refinement of `𝒱`
(`Cech.GCovering.fibre_vanishing`), by induction on the number of faces of `P`:

* for the closure of one simplex `σ` (`Cech.GCovering.fibre_base`), with `U₀ ∈ σ`, the identity
  is contiguous to `U × V ↦ U₀ × V` on the faces over `σ`, which factors through
  `(K(𝒱), K(𝒱|B))`, whose classes vanish on a refinement since `Ȟⁱ(Y, B) = 0`;
* otherwise `P` is the union of `P` without a maximal face `σ` and the closure of `σ`, and the
  Mayer–Vietoris sequence of the fibre pairs (`Cech.GCovering.fibreQuad`) with the naturality of
  its maps reduces the claim to the pieces and to their intersection, in one degree less.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Smith

universe u v

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L L' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]

/-- **The cohomology of `C(L', L)` vanishes if `L'` has no faces.** -/
theorem subsingleton_tripleCohomology_of_forall_notMem (h : L ≤ L') (hL' : ∀ s, s ∉ L')
    (A : ModuleCat.{max u v} R) (n : ℕ) :
    Subsingleton (((tripleChainComplex K R h).linearYonedaObj R A).homology n) := by
  have hX : Subsingleton ((tripleChainComplex K R h).X n) := ⟨fun x y => by
    have h0 : ∀ z : (tripleChainComplex K R h).X n, z = 0 := fun z => by
      refine Subtype.ext ?_
      have hz := z.2
      have he : {c : RelCell K L n | c.cell.1.1 ∈ L'} = ∅ :=
        eq_empty_of_forall_notMem fun c hc => hL' _ hc
      change z.1 ∈ Finsupp.supported R R {c : RelCell K L n | c.cell.1.1 ∈ L'} at hz
      rw [he, Finsupp.supported_empty, Submodule.mem_bot] at hz
      exact hz
    rw [h0 x, h0 y]⟩
  refine ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_)
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun f g => ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [Subsingleton.elim x 0, map_zero, map_zero]

end TopComb.Smith

namespace TopComb.Cech

universe u v

namespace GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {𝒰 : Covering X} {B : Set Y}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The closure of a finite set** `σ`: its nonempty subsets. -/
def closurePre {ι : Type*} (σ : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ t ⊆ σ}
  isRelLowerSet_faces := fun {_} ⟨ht, hts⟩ => ⟨ht, fun _ h't ht' => ⟨ht', h't.trans hts⟩⟩

section Base

variable {𝒱 : Covering Y} {σ : Finset 𝒰.Vertex}

theorem mem_prodPre_closurePre {T : PreAbstractSimplicialComplex 𝒱.Vertex}
    {t : Finset (prodCovering 𝒰 𝒱).Vertex} (ht : t.Nonempty) (hfst : ∀ W ∈ t, prodFst W ∈ σ)
    (hsnd : t.image prodSnd ∈ T) : t ∈ prodPre 𝒱 (closurePre σ) T := by
  refine ⟨ht, ⟨ht.image _, fun U hU => ?_⟩, hsnd⟩
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hU
  exact hfst W hW

theorem mem_nerve_of_forall_prodFst_mem (hσ : σ ∈ 𝒰.nerve)
    {t : Finset (prodCovering 𝒰 𝒱).Vertex} (ht : t.Nonempty) (hfst : ∀ W ∈ t, prodFst W ∈ σ)
    (hsnd : t.image prodSnd ∈ 𝒱.nerve) : t ∈ (prodCovering 𝒰 𝒱).nerve := by
  refine mem_nerve_prodCovering_iff.2 ⟨ht, (𝒰.nerve.isRelLowerSet_faces hσ).2 ?_ (ht.image _),
    hsnd⟩
  intro U hU
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hU
  exact hfst W hW

theorem forall_prodFst_mem_of_mem {T : PreAbstractSimplicialComplex 𝒱.Vertex}
    {t : Finset (prodCovering 𝒰 𝒱).Vertex} (ht : t ∈ prodPre 𝒱 (closurePre σ) T) :
    ∀ W ∈ t, prodFst W ∈ σ :=
  fun _ hW => ht.2.1.2 (Finset.mem_image_of_mem _ hW)

variable (B) in
/-- **The fibre over a simplex**: every class of `Hⁱ(σ̄ ⊠ K(𝒱), σ̄ ⊠ K(𝒱|B))` vanishes on a
refinement of `𝒱` if `Ȟⁱ(Y, B; M) = 0`. With `U₀ ∈ σ`, the identity is contiguous to
`U × V ↦ U₀ × V` on the faces over `σ`, and this map factors through `(K(𝒱), K(𝒱|B))`. -/
theorem fibre_base (hσ : σ ∈ 𝒰.nerve) {i : ℕ}
    (hY : Subsingleton (cohomology PUnit.{1} Y B M i))
    (c : fibreCohomology B M 𝒱 (closurePre σ) i) :
    ∃ (𝒱' : Covering Y) (_ : 𝒱'.Refines 𝒱) (l : 𝒱'.Vertex → 𝒱.Vertex)
      (hl : IsProjection 𝒱' 𝒱 l),
      (fibreMap B M hl (closurePre σ) i).hom c = 0 := by
  classical
  obtain ⟨U₀, hU₀⟩ := hσ.1
  let f₀ : (prodCovering 𝒰 𝒱).Vertex → (prodCovering 𝒰 𝒱).Vertex :=
    fun W => if prodFst W ∈ σ then W else prodPair U₀ (prodSnd W)
  have hf₀ : ∀ W, prodFst (f₀ W) ∈ σ ∧ prodSnd (f₀ W) = prodSnd W := fun W => by
    by_cases h : prodFst W ∈ σ
    · have e : f₀ W = W := by simp [f₀, h]
      rw [e]
      exact ⟨h, rfl⟩
    · have e : f₀ W = prodPair U₀ (prodSnd W) := by simp [f₀, h]
      rw [e, prodFst_prodPair, prodSnd_prodPair]
      exact ⟨hU₀, rfl⟩
  have hsnd : ∀ {φ ψ : (prodCovering 𝒰 𝒱).Vertex → (prodCovering 𝒰 𝒱).Vertex},
      (∀ W, prodSnd (φ W) = prodSnd W) → (∀ W, prodSnd (ψ W) = prodSnd W) →
      ∀ s : Finset (prodCovering 𝒰 𝒱).Vertex,
        (s.image φ ∪ s.image ψ).image prodSnd = s.image prodSnd := fun {φ ψ} hφ hψ s => by
    rw [Finset.image_union, Finset.image_image, Finset.image_image,
      Finset.image_congr (f := prodSnd ∘ φ) (g := prodSnd) fun W _ => hφ W,
      Finset.image_congr (f := prodSnd ∘ ψ) (g := prodSnd) fun W _ => hψ W, Finset.union_self]
  have hfst : ∀ {φ ψ : (prodCovering 𝒰 𝒱).Vertex → (prodCovering 𝒰 𝒱).Vertex},
      (∀ W, prodFst (φ W) ∈ σ) → (∀ W, prodFst (ψ W) ∈ σ) →
      ∀ s : Finset (prodCovering 𝒰 𝒱).Vertex, ∀ W ∈ s.image φ ∪ s.image ψ, prodFst W ∈ σ :=
    fun {φ ψ} hφ hψ s W hW => by
      rcases Finset.mem_union.1 hW with hW | hW <;> obtain ⟨W', -, rfl⟩ := Finset.mem_image.1 hW
      exacts [hφ W', hψ W']
  have hg₀ : ∀ W : (prodCovering 𝒰 𝒱).Vertex, prodFst (prodPair U₀ (prodSnd W)) ∈ σ ∧
      prodSnd (prodPair U₀ (prodSnd W)) = prodSnd W := fun W => by
    rw [prodFst_prodPair, prodSnd_prodPair]
    exact ⟨hU₀, rfl⟩
  -- the union of the images of a face under two maps of this kind
  have hu : ∀ {φ ψ : (prodCovering 𝒰 𝒱).Vertex → (prodCovering 𝒰 𝒱).Vertex},
      (∀ W, prodFst (φ W) ∈ σ ∧ prodSnd (φ W) = prodSnd W) →
      (∀ W, prodFst (ψ W) ∈ σ ∧ prodSnd (ψ W) = prodSnd W) →
      ∀ {T : PreAbstractSimplicialComplex 𝒱.Vertex} {s : Finset (prodCovering 𝒰 𝒱).Vertex},
        s.Nonempty → s.image prodSnd ∈ T →
        s.image φ ∪ s.image ψ ∈ prodPre 𝒱 (closurePre σ) T := fun {φ ψ} hφ hψ {T} s hs hT => by
    refine mem_prodPre_closurePre ((hs.image _).mono subset_union_left)
      (hfst (fun W => (hφ W).1) (fun W => (hψ W).1) s) ?_
    rwa [hsnd (fun W => (hφ W).2) (fun W => (hψ W).2)]
  have huK : ∀ {φ ψ : (prodCovering 𝒰 𝒱).Vertex → (prodCovering 𝒰 𝒱).Vertex},
      (∀ W, prodFst (φ W) ∈ σ ∧ prodSnd (φ W) = prodSnd W) →
      (∀ W, prodFst (ψ W) ∈ σ ∧ prodSnd (ψ W) = prodSnd W) →
      ∀ ⦃s : Finset (prodCovering 𝒰 𝒱).Vertex⦄, s ∈ (prodCovering 𝒰 𝒱).nerve →
        s.image φ ∪ s.image ψ ∈ (prodCovering 𝒰 𝒱).nerve := fun {φ ψ} hφ hψ s hs => by
    have hs' := mem_nerve_prodCovering_iff.1 hs
    refine mem_nerve_of_forall_prodFst_mem hσ ((hs'.1.image _).mono subset_union_left)
      (hfst (fun W => (hφ W).1) (fun W => (hψ W).1) s) ?_
    rw [hsnd (fun W => (hφ W).2) (fun W => (hψ W).2)]
    exact hs'.2.2
  let F : SimplicialMap (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex
      (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex :=
    ⟨f₀, fun s hs => by simpa using huK hf₀ hf₀ hs⟩
  let G : SimplicialMap (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex
      (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex :=
    ⟨fun W => prodPair U₀ (prodSnd W), fun s hs => by simpa using huK hg₀ hg₀ hs⟩
  let Pi : SimplicialMap (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex
      𝒱.nerve.toPreAbstractSimplicialComplex :=
    ⟨prodSnd, fun _ hs => (mem_nerve_prodCovering_iff.1 hs).2.2⟩
  have hJ : ∀ {t : Finset 𝒱.Vertex}, t.Nonempty →
      (t.image (prodPair U₀)).image prodSnd = t ∧ ∀ W ∈ t.image (prodPair U₀), prodFst W ∈ σ :=
    fun {t} _ => by
      refine ⟨?_, fun W hW => ?_⟩
      · rw [Finset.image_image]
        exact (Finset.image_congr fun V _ => prodSnd_prodPair U₀ V).trans Finset.image_id'
      · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hW
        rw [prodFst_prodPair]
        exact hU₀
  let J : SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex
      (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex :=
    ⟨prodPair U₀, fun t ht => mem_nerve_of_forall_prodFst_mem hσ (ht.1.image _) (hJ ht.1).2
      ((hJ ht.1).1.symm ▸ ht)⟩
  have hJT : ∀ {S : Set Y} ⦃t : Finset 𝒱.Vertex⦄, t ∈ 𝒱.subnerve .rel S →
      t.image J ∈ prodPre 𝒱 (closurePre σ) (𝒱.subnerve .rel S) := fun {S} t ht =>
    mem_prodPre_closurePre (ht.1.image _) (hJ ht.1).2 ((hJ ht.1).1.symm ▸ ht)
  have hPiT : ∀ {S : Set Y} ⦃s : Finset (prodCovering 𝒰 𝒱).Vertex⦄,
      s ∈ prodPre 𝒱 (closurePre σ) (𝒱.subnerve .rel S) → s.image Pi ∈ 𝒱.subnerve .rel S :=
    fun {_} _ hs => hs.2.2
  have hFG : ∀ {S : Set Y} ⦃s : Finset (prodCovering 𝒰 𝒱).Vertex⦄,
      s ∈ prodPre 𝒱 (closurePre σ) (𝒱.subnerve .rel S) →
      s.image F ∪ s.image G ∈ prodPre 𝒱 (closurePre σ) (𝒱.subnerve .rel S) :=
    fun {_} _ hs => hu hf₀ hg₀ hs.1 hs.2.2
  -- `F` is the identity on the faces over `σ`
  have hF : Smith.tripleChainMap R (f := F) (fun _ hs => Smith.RelChain.mapsTo_left hFG hs)
      (fun _ hs => Smith.RelChain.mapsTo_left hFG hs) (fibreRel_le B 𝒱 (closurePre σ))
      (fibreRel_le B 𝒱 (closurePre σ)) = 𝟙 _ := by
    rw [Smith.tripleChainMap_congr_of_eqOn R _ _ (g := SimplicialMap.id _)
      (fun s hs W hW => by
        rw [SimplicialMap.id_apply]
        change f₀ W = W
        simp [f₀, forall_prodFst_mem_of_mem hs W hW])
      _ _ (Smith.image_id_mem le_rfl) (Smith.image_id_mem le_rfl)]
    exact Smith.tripleChainMap_id R _ _ SimplicialMap.id_apply _ _
  -- `F` and `G` are contiguous
  have hcont := Smith.tripleCohomologyMap_eq_of_areContiguous (R := R) (f := F) (g := G)
    (fibreRel_le B 𝒱 (closurePre σ)) (fibreRel_le B 𝒱 (closurePre σ)) (fun _ hs => hFG hs)
    (fun _ hs => hFG hs) (fun _ hs => huK hf₀ hg₀ hs) M i
  -- `G = J ∘ Π`
  have hG := Smith.tripleChainMap_comp_eq R (fibreRel_le B 𝒱 (closurePre σ))
    (𝒱.subnerve_mono (k := .rel) (subset_univ B)) (fibreRel_le B 𝒱 (closurePre σ)) Pi
    (fun _ hs => hPiT hs) (fun _ hs => hPiT hs) J (fun _ ht => hJT ht) (fun _ ht => hJT ht) G
    (fun _ hs => Smith.RelChain.mapsTo_right hFG hs)
    (fun _ hs => Smith.RelChain.mapsTo_right hFG hs) fun _ => rfl
  set d := (Smith.cohomologyMap (Smith.tripleChainMap R (f := J) (fun _ ht => hJT ht)
    (fun _ ht => hJT ht) (𝒱.subnerve_mono (k := .rel) (subset_univ B))
    (fibreRel_le B 𝒱 (closurePre σ))) M i).hom c with hd
  have hc : c = (Smith.cohomologyMap (Smith.tripleChainMap R (f := Pi) (fun _ hs => hPiT hs)
      (fun _ hs => hPiT hs) (fibreRel_le B 𝒱 (closurePre σ))
      (𝒱.subnerve_mono (k := .rel) (subset_univ B))) M i).hom d := by
    rw [hd, Smith.cohomologyMap_comp_apply, hG, hcont, hF, Smith.cohomologyMap_id]
    rfl
  -- the class `d` vanishes on a refinement
  have : IsIso (cohomologyToIn PUnit.{1} .rel (subset_univ B) M i) :=
    isIso_cohomologyToIn_univ (G := PUnit.{1}) .rel M i B
  have hsub : Subsingleton (cohomologyIn PUnit.{1} Y (subset_univ B) M i) :=
    (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ B) M i)).toLinearEquiv.toEquiv.symm
      |>.subsingleton
  obtain ⟨𝒱', f, hf⟩ := exists_map_eq_zero_of_ι_eq_zero
    (cohomologyInDiagram PUnit.{1} Y .rel (subset_univ B) M i) (x := d)
    (@Subsingleton.elim _ hsub _ _)
  have hl := (leOfHom f).isProjection_projection
  refine ⟨𝒱', leOfHom f, _, hl, ?_⟩
  let Pi' : SimplicialMap (prodCovering 𝒰 𝒱').nerve.toPreAbstractSimplicialComplex
      𝒱'.nerve.toPreAbstractSimplicialComplex :=
    ⟨prodSnd, fun _ hs => (mem_nerve_prodCovering_iff.1 hs).2.2⟩
  let H : SimplicialMap (prodCovering 𝒰 𝒱').nerve.toPreAbstractSimplicialComplex
      𝒱.nerve.toPreAbstractSimplicialComplex :=
    ⟨fun W => (leOfHom f).projection (prodSnd W), fun s hs => by
      have := hl.image_mem_nerve (mem_nerve_prodCovering_iff.1 hs).2.2
      rwa [Finset.image_image] at this⟩
  have hH : ∀ {S : Set Y} ⦃s : Finset (prodCovering 𝒰 𝒱').Vertex⦄,
      s ∈ prodPre 𝒱' (closurePre σ) (𝒱'.subnerve .rel S) → s.image H ∈ 𝒱.subnerve .rel S :=
    fun {S} s hs => by
      have := IsProjectionAlong.image_mem_subnerve (f := id) hl subset_rfl hs.2.2
      rwa [Finset.image_image] at this
  have hPi' : ∀ {S : Set Y} ⦃s : Finset (prodCovering 𝒰 𝒱').Vertex⦄,
      s ∈ prodPre 𝒱' (closurePre σ) (𝒱'.subnerve .rel S) → s.image Pi' ∈ 𝒱'.subnerve .rel S :=
    fun {_} _ hs => hs.2.2
  have e₁ := Smith.tripleChainMap_comp_eq R (fibreRel_le B 𝒱' (closurePre σ))
    (fibreRel_le B 𝒱 (closurePre σ)) (𝒱.subnerve_mono (k := .rel) (subset_univ B))
    (isProjection_prodRefine (𝒰 := 𝒰) hl).simplicialMap
    (fun _ hs => prodRefine_mem_fibre hl hs) (fun _ hs => prodRefine_mem_fibre hl hs) Pi
    (fun _ hs => hPiT hs) (fun _ hs => hPiT hs) H (fun _ hs => hH hs) (fun _ hs => hH hs)
    fun W => prodSnd_prodRefine _ W
  have e₂ := Smith.tripleChainMap_comp_eq R (fibreRel_le B 𝒱' (closurePre σ))
    (𝒱'.subnerve_mono (k := .rel) (subset_univ B)) (𝒱.subnerve_mono (k := .rel) (subset_univ B))
    Pi' (fun _ hs => hPi' hs) (fun _ hs => hPi' hs)
    (IsProjectionAlong.simplicialMap (f := id) hl)
    (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) hl subset_rfl hs)
    (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) hl subset_rfl hs) H
    (fun _ hs => hH hs) (fun _ hs => hH hs) fun _ => rfl
  rw [hc, fibreMap, Smith.cohomologyMap_comp_apply, e₁, ← e₂, ← Smith.cohomologyMap_comp_apply]
  change (Smith.cohomologyMap _ M i).hom
    (((cohomologyInDiagram PUnit.{1} Y .rel (subset_univ B) M i).map f).hom d) = 0
  rw [hf]
  exact map_zero _

end Base

section Induction

variable {𝒱 𝒱' 𝒱'' : Covering Y}

theorem fibreMap_eq_zero_of_comp {l : 𝒱'.Vertex → 𝒱.Vertex} {m : 𝒱''.Vertex → 𝒱'.Vertex}
    {k : 𝒱''.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l) (hm : IsProjection 𝒱'' 𝒱' m)
    (hk : IsProjection 𝒱'' 𝒱 k) {P : PreAbstractSimplicialComplex 𝒰.Vertex} {i : ℕ}
    {c : fibreCohomology B M 𝒱 P i} (h : (fibreMap B M hl P i).hom c = 0) :
    (fibreMap B M hk P i).hom c = 0 := by
  rw [fibreMap_eq M hk (hl.comp hm) P i, fibreMap_comp_apply M hl hm P i c, h]
  exact map_zero _

/-- **The faces of `P` other than a maximal face `σ`.** -/
def eraseMax (P : PreAbstractSimplicialComplex 𝒰.Vertex) (σ : Finset 𝒰.Vertex)
    (hmax : ∀ t ∈ P, t.card ≤ σ.card) : PreAbstractSimplicialComplex 𝒰.Vertex where
  faces := {t | t ∈ P ∧ t ≠ σ}
  isRelLowerSet_faces := fun {t} ⟨ht, htσ⟩ => ⟨(P.isRelLowerSet_faces ht).1, fun _ h't ht' =>
    ⟨(P.isRelLowerSet_faces ht).2 h't ht', fun h => htσ (Finset.eq_of_subset_of_card_le
      (h ▸ h't) (hmax t ht)).symm⟩⟩

/-- **The proper faces of `σ`.** -/
def properFaces (σ : Finset 𝒰.Vertex) : PreAbstractSimplicialComplex 𝒰.Vertex where
  faces := {t | t.Nonempty ∧ t ⊆ σ ∧ t ≠ σ}
  isRelLowerSet_faces := fun {_} ⟨ht, htσ, hne⟩ => ⟨ht, fun _ h't ht' =>
    ⟨ht', h't.trans htσ, fun h => hne (htσ.antisymm (h ▸ h't))⟩⟩

variable (B) in
/-- **Vanishing of the fibre cohomology on refinements**: if `Ȟⁱ(Y, B; M) = 0` for `i < n` and
`𝒰` is finite, every class of `Hⁱ(P ⊠ K(𝒱), P ⊠ K(𝒱|B); M)`, `i < n`, for a subcomplex `P` of
`K(𝒰)` vanishes on a refinement of `𝒱`. -/
theorem fibre_vanishing [Finite 𝒰.Vertex] {n : ℕ}
    (hY : ∀ i < n, Subsingleton (cohomology PUnit.{1} Y B M i))
    (P : PreAbstractSimplicialComplex 𝒰.Vertex) (hP : P ≤ 𝒰.nerve.toPreAbstractSimplicialComplex)
    {i : ℕ} (hi : i < n) (𝒱 : Covering Y) (c : fibreCohomology B M 𝒱 P i) :
    ∃ (𝒱' : Covering Y) (_ : 𝒱'.Refines 𝒱) (l : 𝒱'.Vertex → 𝒱.Vertex)
      (hl : IsProjection 𝒱' 𝒱 l),
      (fibreMap B M hl P i).hom c = 0 := by
  classical
  suffices H : ∀ N, ∀ P : PreAbstractSimplicialComplex 𝒰.Vertex, P.faces.ncard = N →
      P ≤ 𝒰.nerve.toPreAbstractSimplicialComplex → ∀ i < n, ∀ (𝒱 : Covering Y)
      (c : fibreCohomology B M 𝒱 P i), ∃ (𝒱' : Covering Y) (_ : 𝒱'.Refines 𝒱)
      (l : 𝒱'.Vertex → 𝒱.Vertex) (hl : IsProjection 𝒱' 𝒱 l), (fibreMap B M hl P i).hom c = 0 from
    H _ P rfl hP i hi 𝒱 c
  clear hP hi c
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P hN hP i hi 𝒱 c
  have hfin : ∀ P' : PreAbstractSimplicialComplex 𝒰.Vertex, P'.faces.Finite :=
    fun _ => Set.toFinite _
  by_cases hne : P.faces.Nonempty
  swap
  · have : Subsingleton (fibreCohomology B M 𝒱 P i) :=
      Smith.subsingleton_tripleCohomology_of_forall_notMem (fibreRel_le B 𝒱 P)
        (fun s hs => hne ⟨_, hs.2.1⟩) M i
    refine ⟨𝒱, Refines.refl 𝒱, id, isProjection_id 𝒱, ?_⟩
    rw [Subsingleton.elim c 0]
    exact map_zero _
  obtain ⟨σ, hσP, hmax⟩ := (hfin P).toFinset.exists_max_image Finset.card (by simpa using hne)
  rw [Set.Finite.mem_toFinset] at hσP
  replace hmax : ∀ t ∈ P, t.card ≤ σ.card := fun t ht =>
    hmax t ((Set.Finite.mem_toFinset _).2 ht)
  let P₁ := eraseMax P σ hmax
  let P₂ := closurePre σ
  let P₃ := properFaces σ
  have h₁ : P₁ ≤ P := fun _ ht => ht.1
  have h₂ : P₂ ≤ P := fun _ ht => (P.isRelLowerSet_faces hσP).2 ht.2 ht.1
  have h₃₁ : P₃ ≤ P₁ := fun _ ht => ⟨(P.isRelLowerSet_faces hσP).2 ht.2.1 ht.1, ht.2.2⟩
  have h₃₂ : P₃ ≤ P₂ := fun _ ht => ⟨ht.1, ht.2.1⟩
  have hcov : ∀ t ∈ P, t ∈ P₁ ∨ t ∈ P₂ := fun t ht => by
    by_cases h : t = σ
    · exact Or.inr ⟨h ▸ (P.isRelLowerSet_faces hσP).1, h.le⟩
    · exact Or.inl ⟨ht, h⟩
  have hsep : ∀ t ∈ P₁, t ∈ P₂ → t ∈ P₃ := fun _ ht₁ ht₂ => ⟨ht₂.1, ht₂.2, ht₁.2⟩
  have hlt : ∀ P' : PreAbstractSimplicialComplex 𝒰.Vertex, P' ≤ P → σ ∉ P' →
      P'.faces.ncard < N := fun P' hP' hσ' => hN ▸ Set.ncard_lt_ncard
        ⟨fun _ ht => hP' ht, fun h => hσ' (h hσP)⟩ (hfin P)
  have ih₁ := ih _ (hlt P₁ h₁ fun h => h.2 rfl) P₁ rfl (h₁.trans hP)
  have ih₃ := ih _ (hlt P₃ (h₃₁.trans h₁) fun h => h.2.2 rfl) P₃ rfl (h₃₁.trans (h₁.trans hP))
  let Q := fun 𝒲 : Covering Y => fibreQuad B 𝒲 h₁ h₂ h₃₁ h₃₂ hcov hsep
  -- the restrictions of `c` to the pieces vanish on a common refinement
  obtain ⟨𝒱₁, hr₁, l₁, hl₁, hc₁⟩ := ih₁ i hi 𝒱 ((Smith.cohomologyMap ((Q 𝒱).j₁ R) M i).hom c)
  obtain ⟨𝒱₂, -, l₂, hl₂, hc₂⟩ := fibre_base B M (hP hσP) (hY i hi)
    ((Smith.cohomologyMap ((Q 𝒱).j₂ R) M i).hom c)
  obtain ⟨m₁, hm₁⟩ := (inf_refines_left 𝒱₁ 𝒱₂).exists_isProjection
  obtain ⟨m₂, hm₂⟩ := (inf_refines_right 𝒱₁ 𝒱₂).exists_isProjection
  have hk := hl₁.comp hm₁
  have hmaps := mapsTo_fibreQuad B hk h₁ h₂ h₃₁ h₃₂ hcov hsep
  have hprod : (Q (𝒱₁.inf 𝒱₂)).toProd M i ((fibreMap B M hk P i).hom c) = 0 := by
    have := Smith.MVQuad.toProd_naturality hmaps R M i c
    refine this.trans (Prod.ext ?_ ?_)
    · exact fibreMap_eq_zero_of_comp M hl₁ hm₁ hk hc₁
    · exact fibreMap_eq_zero_of_comp M hl₂ hm₂ hk hc₂
  cases i with
  | zero =>
    refine ⟨_, (inf_refines_left 𝒱₁ 𝒱₂).trans hr₁, _, hk,
      Smith.MVQuad.injective_toProd_zero (Q (𝒱₁.inf 𝒱₂)) M ?_⟩
    rw [hprod]
    exact (map_zero _).symm
  | succ j =>
    obtain ⟨d, hd⟩ := ((Q (𝒱₁.inf 𝒱₂)).exact_connecting_toProd M j _).1 hprod
    obtain ⟨𝒱₃, hr₃, l₃, hl₃, hd₃⟩ := ih₃ j (Nat.lt_of_succ_lt hi) _ d
    refine ⟨𝒱₃, hr₃.trans ((inf_refines_left 𝒱₁ 𝒱₂).trans hr₁), _, hk.comp hl₃, ?_⟩
    rw [fibreMap_comp_apply M hk hl₃ P (j + 1) c, ← hd]
    have hmaps₃ := mapsTo_fibreQuad B hl₃ h₁ h₂ h₃₁ h₃₂ hcov hsep
    have := congrArg (fun φ => φ.hom d) (Smith.MVQuad.connecting_naturality hmaps₃ R M j)
    refine this.trans ?_
    change ((Q 𝒱₃).connecting M j).hom ((fibreMap B M hl₃ P₃ j).hom d) = 0
    rw [hd₃]
    exact map_zero _

end Induction

section Product

variable {𝒱 𝒱' : Covering Y}

/-- Refining `𝒱` refines `𝒰 × 𝒱`. -/
theorem prodCovering_refines (h : 𝒱'.Refines 𝒱) :
    (prodCovering 𝒰 𝒱').Refines (prodCovering 𝒰 𝒱) := fun _ hW => by
  obtain ⟨U, hU, V', hV', rfl⟩ := hW
  obtain ⟨V, hV, hV'V⟩ := h V' hV'
  exact ⟨U ×ˢ V, mem_image2_of_mem hU hV, prod_mono subset_rfl hV'V⟩

variable (B) in
/-- **Vanishing on the nerves of product coverings**: if `Ȟⁱ(Y, B; M) = 0` for `i < n` and `𝒰`
is finite, every class of `Hⁱ(K(𝒰 × 𝒱), K(𝒰 × 𝒱|X × B); M)`, `i < n`, vanishes on
`𝒰 × 𝒱'` for a refinement `𝒱'` of `𝒱`. -/
theorem exists_tripleCohomologyMap_prod_eq_zero [Finite 𝒰.Vertex] {n : ℕ}
    (hY : ∀ i < n, Subsingleton (cohomology PUnit.{1} Y B M i)) {i : ℕ} (hi : i < n)
    (𝒱 : Covering Y)
    (y : (prodCovering 𝒰 𝒱).tripleCohomology .rel (subset_univ (univ ×ˢ B)) M i) :
    ∃ (𝒱' : Covering Y) (_ : 𝒱'.Refines 𝒱) (l : 𝒱'.Vertex → 𝒱.Vertex)
      (hl : IsProjection 𝒱' 𝒱 l),
      ((isProjection_prodRefine (𝒰 := 𝒰) hl).tripleCohomologyMap .rel
        (subset_univ (univ ×ˢ B)) M i).hom y = 0 := by
  let N := 𝒰.nerve.toPreAbstractSimplicialComplex
  have hA : ∀ 𝒲 : Covering Y, (prodCovering 𝒰 𝒲).subnerve .rel (univ ×ˢ B) = fibreRel B 𝒲 N :=
    fun _ => subnerve_prod_prodCovering B
  have hU : ∀ 𝒲 : Covering Y, (prodCovering 𝒰 𝒲).subnerve .rel univ = fibreTop 𝒲 N :=
    fun _ => subnerve_univ_prodCovering
  have hsub : ∀ 𝒲 : Covering Y, (prodCovering 𝒰 𝒲).subnerve .rel (univ ×ˢ B) ≤
      (prodCovering 𝒰 𝒲).subnerve .rel univ :=
    fun 𝒲 => (prodCovering 𝒰 𝒲).subnerve_mono (k := .rel) (subset_univ (univ ×ˢ B))
  -- the identifications of the pairs
  let a := Smith.tripleChainMap R
    (f := SimplicialMap.id (prodCovering 𝒰 𝒱).nerve.toPreAbstractSimplicialComplex)
    (Smith.image_id_mem (hA 𝒱).ge)
    (Smith.image_id_mem (hU 𝒱).ge) (fibreRel_le B 𝒱 N) (hsub 𝒱)
  let b := fun 𝒲 : Covering Y => Smith.tripleChainMap R
    (f := SimplicialMap.id (prodCovering 𝒰 𝒲).nerve.toPreAbstractSimplicialComplex)
    (Smith.image_id_mem (hA 𝒲).le) (Smith.image_id_mem (hU 𝒲).le) (hsub 𝒲) (fibreRel_le B 𝒲 N)
  have hba : b 𝒱 ≫ a = 𝟙 _ := by
    rw [Smith.tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _ (SimplicialMap.id _)
      (Smith.image_id_mem le_rfl) (Smith.image_id_mem le_rfl) fun _ => by
        simp only [SimplicialMap.id_apply]]
    exact Smith.tripleChainMap_id R _ _ SimplicialMap.id_apply _ _
  set z := (Smith.cohomologyMap a M i).hom y with hz
  have hy : y = (Smith.cohomologyMap (b 𝒱) M i).hom z := by
    rw [hz, Smith.cohomologyMap_comp_apply, hba, Smith.cohomologyMap_id]
    rfl
  obtain ⟨𝒱', hr, l, hl, h0⟩ := fibre_vanishing B M hY N le_rfl hi 𝒱 z
  refine ⟨𝒱', hr, l, hl, ?_⟩
  have hp := isProjection_prodRefine (𝒰 := 𝒰) hl
  have hp' : IsProjectionAlong id (prodCovering 𝒰 𝒱') (prodCovering 𝒰 𝒱) (prodRefine l) := hp
  have hH : ∀ ⦃s : Finset (prodCovering 𝒰 𝒱').Vertex⦄,
      s ∈ (prodCovering 𝒰 𝒱').subnerve .rel (Set.univ ×ˢ B) →
        s.image hp.simplicialMap ∈ fibreRel B 𝒱 N :=
    fun _ hs => prodRefine_mem_fibre hl ((hA 𝒱').le hs)
  have hH' : ∀ ⦃s : Finset (prodCovering 𝒰 𝒱').Vertex⦄,
      s ∈ (prodCovering 𝒰 𝒱').subnerve .rel Set.univ → s.image hp.simplicialMap ∈ fibreTop 𝒱 N :=
    fun _ hs => prodRefine_mem_fibre hl ((hU 𝒱').le hs)
  have e₁ := Smith.tripleChainMap_comp_eq R (hsub 𝒱') (hsub 𝒱) (fibreRel_le B 𝒱 N)
    hp'.simplicialMap (fun _ hs => hp'.image_mem_subnerve subset_rfl hs)
    (fun _ hs => hp'.image_mem_subnerve subset_rfl hs)
    (SimplicialMap.id _) (Smith.image_id_mem (hA 𝒱).le) (Smith.image_id_mem (hU 𝒱).le)
    hp.simplicialMap hH hH' fun v => SimplicialMap.id_apply _
  have e₂ := Smith.tripleChainMap_comp_eq R (hsub 𝒱') (fibreRel_le B 𝒱' N) (fibreRel_le B 𝒱 N)
    (SimplicialMap.id _) (Smith.image_id_mem (hA 𝒱').le) (Smith.image_id_mem (hU 𝒱').le)
    hp.simplicialMap (fun _ hs => prodRefine_mem_fibre hl hs)
    (fun _ hs => prodRefine_mem_fibre hl hs) hp.simplicialMap hH hH'
    fun v => congrArg _ (SimplicialMap.id_apply v)
  rw [hy]
  change (Smith.cohomologyMap _ M i).hom ((Smith.cohomologyMap (b 𝒱) M i).hom z) = 0
  rw [Smith.cohomologyMap_comp_apply, e₁, ← e₂, ← Smith.cohomologyMap_comp_apply]
  change (Smith.cohomologyMap (b 𝒱') M i).hom ((fibreMap B M hl N i).hom z) = 0
  rw [h0]
  exact map_zero _

end Product

end GCovering

open GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]

/-- **Vanishing of the Čech cohomology of `(X × Y, X × B)`**: for compact `X` and `Y`, if
`Ȟⁱ(Y, B; M) = 0` for `i < n`, then `Ȟⁱ(X × Y, X × B; M) = 0` for `i < n`. -/
theorem subsingleton_cohomology_prod [CompactSpace X] [CompactSpace Y] (B : Set Y)
    (M : ModuleCat.{max u v} R) {n : ℕ}
    (hY : ∀ i < n, Subsingleton (cohomology PUnit.{1} Y B M i)) {i : ℕ} (hi : i < n) :
    Subsingleton (cohomology PUnit.{1} (X × Y) (univ ×ˢ B) M i) := by
  have hB : (univ : Set X) ×ˢ B ⊆ univ := subset_univ _
  have : IsIso (cohomologyToIn PUnit.{1} .rel hB M i) :=
    isIso_cohomologyToIn_univ (G := PUnit.{1}) (X := X × Y) .rel M i _
  suffices h : ∀ x : cohomologyIn PUnit.{1} (X × Y) hB M i, x = 0 by
    have : Subsingleton (cohomologyIn PUnit.{1} (X × Y) hB M i) :=
      ⟨fun x x' => (h x).trans (h x').symm⟩
    exact (asIso (cohomologyToIn PUnit.{1} .rel hB M i)).toLinearEquiv.toEquiv.subsingleton
  intro x
  obtain ⟨𝒲, y, rfl⟩ := exists_ι_eq_of_isFiltered
    (cohomologyInDiagram PUnit.{1} (X × Y) .rel (subset_univ ((univ : Set X) ×ˢ B)) M i) x
  obtain ⟨𝒰, h𝒰, 𝒱, href⟩ := exists_prodCovering_refines 𝒲
  have := finite_vertex_of_finite h𝒰
  change (toCohomologyIn .rel (subset_univ ((univ : Set X) ×ˢ B)) M i 𝒲).hom y = 0
  obtain ⟨𝒱', hr, l, hl, h0⟩ := exists_tripleCohomologyMap_prod_eq_zero B M hY hi 𝒱
    ((href.isProjection_projection.tripleCohomologyMap .rel _ M i).hom y)
  have e₁ := IsProjection.tripleCohomologyMap_comp_toCohomologyIn (k := .rel)
    (hBA := subset_univ ((univ : Set X) ×ˢ B)) (M := M) (n := i) href href.isProjection_projection
  have e₂ := IsProjection.tripleCohomologyMap_comp_toCohomologyIn (k := .rel)
    (hBA := subset_univ ((univ : Set X) ×ˢ B)) (M := M) (n := i) (prodCovering_refines (𝒰 := 𝒰) hr)
    (isProjection_prodRefine (𝒰 := 𝒰) hl)
  calc _ = (toCohomologyIn .rel (subset_univ ((univ : Set X) ×ˢ B)) M i (prodCovering 𝒰 𝒱)).hom
        ((href.isProjection_projection.tripleCohomologyMap .rel _ M i).hom y) := by
          rw [← e₁]; rfl
    _ = (toCohomologyIn .rel (subset_univ ((univ : Set X) ×ˢ B)) M i (prodCovering 𝒰 𝒱')).hom
        (((isProjection_prodRefine (𝒰 := 𝒰) hl).tripleCohomologyMap .rel _ M i).hom
          ((href.isProjection_projection.tripleCohomologyMap .rel _ M i).hom y)) := by
          rw [← e₂]; rfl
    _ = 0 := by rw [h0]; exact map_zero _

end TopComb.Cech
