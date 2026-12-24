module

public import TopComb.BorelCech.Definition

/-!
# The stages of the Borel construction in Čech cohomology

Let `E_N` be the join of `N + 1` copies of a topological group `G`, the `N`-th stage of Milnor's
join `EG`. The restriction

`Ȟⁿ_G(X, A; M) = Ȟⁿ(EG ×_G X, EG ×_G A; M) → Ȟⁿ(E_N ×_G X, E_N ×_G A; M)`

is an isomorphism for `n < N`, for every topological group `G`, every `G`-space `X` and every closed
invariant subset `A` (`BorelCech.bijective_toStage`). For a compact group `G` the space `E_N` is
compact.

G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 370, defines the equivariant
groups as the limit of the groups of the stages. For the stages of Milnor's join the limit is
`BorelCech.limitCohomology`, and `BorelCech.bijective_toLimit` says that it agrees with the
cohomology of the whole space `EG ×_G X`.

* `BorelCech.stageCohomology G N X A M n`: the groups `Ȟⁿ(E_N ×_G X, E_N ×_G A; M)`;
* `BorelCech.toStage`, `BorelCech.stageRestrict`: the restrictions to a stage;
* `BorelCech.bijective_toStage`, `BorelCech.bijective_stageRestrict`: **the stage theorem**;
* `BorelCech.toStage_naturality`: naturality in the `G`-space;
* `BorelCech.toStage_connecting`: compatibility with the connecting maps of pairs;
* `BorelCech.bijective_toLimit`: **the limit over the stages**.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction TopComb.JoinStages

namespace TopComb.BorelCech

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] {R : Type v} [CommRing R]

/-- **The cohomology of a stage**: `Ȟⁿ(E_N ×_G X, E_N ×_G A; M)`, `E_N` the join of `N + 1` copies
of `G`. -/
abbrev stageCohomology (N : ℕ) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    ModuleCat.{max u v} R :=
  cohomologyOver G (stage G N) X A M n

variable {G X}

/-- The inclusion `E_N → EG`. -/
def stageMap (G : Type u) [Group G] [TopologicalSpace G] (N : ℕ) : C(stage G N, MilnorJoin G) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `E_N → E_{N'}` for `N ≤ N'`. -/
def stageMapLE (G : Type u) [Group G] [TopologicalSpace G] {N N' : ℕ} (h : N ≤ N') :
    C(stage G N, stage G N') :=
  ⟨fun x => ⟨x.1, stage_mono h x.2⟩, continuous_subtype_val.subtype_mk _⟩

variable {A : Set X} {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **The restriction of equivariant Čech cohomology to a stage.** -/
def toStage (N : ℕ) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X A M n ⟶ stageCohomology G X N A M n :=
  mapOver (MonoidHom.id G) (stageMap G N) (.id X) (fun _ _ => rfl) (fun _ _ => rfl)
    (subset_refl _) M n

/-- **The restriction from a stage to an earlier stage.** -/
def stageRestrict {N N' : ℕ} (h : N ≤ N') (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    stageCohomology G X N' A M n ⟶ stageCohomology G X N A M n :=
  mapOver (MonoidHom.id G) (stageMapLE G h) (.id X) (fun _ _ => rfl) (fun _ _ => rfl)
    (subset_refl _) M n

theorem stageRestrict_toStage {N N' : ℕ} (h : N ≤ N') (x : cohomology G X A M n) :
    (stageRestrict h A M n).hom ((toStage N' A M n).hom x) = (toStage N A M n).hom x :=
  mapOver_mapOver _ _ _ _ _ _ rfl rfl rfl _ _ _ x

section StageTheorem

variable [IsTopologicalGroup G] [ContinuousSMul G X] {N : ℕ}

/-- **The stage theorem** (Bredon, *Introduction to Compact Transformation Groups*, p. 370): for
every topological group `G`, every `G`-space `X`, every closed invariant subset `A` and `n < N` the
restriction `Ȟⁿ(EG ×_G X, EG ×_G A; M) → Ȟⁿ(E_N ×_G X, E_N ×_G A; M)` is bijective. -/
theorem bijective_toStage (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (h : n < N) :
    Bijective (toStage (G := G) N (A : Set X) M n).hom := by
  have key : ∀ (Y : Type u) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (f : C(Y, Y))
      (_ : f = .id Y) (hf : ∀ (g : G) y, f (g • y) = MonoidHom.id G g • f y) (k : ℕ), k ≤ n →
        Bijective (AlexanderSpanier.map (M := M) (n := k) R
          (assocMap (MonoidHom.id G) (stageMap G N) f (fun _ _ => rfl) hf)) := by
    rintro Y _ _ _ f rfl hf k hk
    exact bijective_stage Y R (hk.trans_lt h)
  exact bijective_mapOver hA hA (φ := MonoidHom.id G) (i := stageMap G N) (f := .id X)
    (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl _) (fun k hk => key X _ rfl _ k hk)
    fun k hk => key A _ rfl _ k hk

/-- **The stages are stable** (Bredon, p. 370): for `n < N ≤ N'` the restriction
`Ȟⁿ(E_{N'} ×_G X, E_{N'} ×_G A; M) → Ȟⁿ(E_N ×_G X, E_N ×_G A; M)` is bijective. -/
theorem bijective_stageRestrict (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (h : n < N)
    {N' : ℕ} (h' : N ≤ N') : Bijective (stageRestrict (G := G) h' (A : Set X) M n).hom := by
  refine (Bijective.of_comp_iff _ (bijective_toStage (M := M) A hA (h.trans_le h'))).1 ?_
  exact (congrArg Bijective (funext fun x => stageRestrict_toStage h' x)).mpr
    (bijective_toStage A hA h)

/-- **Absolute groups**: `Ȟⁿ_G(X; M) → Ȟⁿ(E_N ×_G X; M)` is bijective for `n < N`. -/
theorem bijective_toStage_empty (h : n < N) :
    Bijective (toStage (G := G) N (∅ : Set X) M n).hom :=
  bijective_toStage ⊥ isClosed_empty h

end StageTheorem

section Naturality

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {B : Set Y}

/-- **Naturality of the restriction to a stage** for equivariant maps `(X, A) → (Y, B)`. -/
theorem toStage_naturality (N : ℕ) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : A ⊆ f ⁻¹' B) (y : cohomology G Y B M n) :
    (toStage N A M n).hom ((mapOver (MonoidHom.id G) (.id (MilnorJoin G)) f (fun _ _ => rfl) hf hAB
        M n).hom y) =
      (mapOver (MonoidHom.id G) (.id (stage G N)) f (fun _ _ => rfl) hf hAB M n).hom
        ((toStage N B M n).hom y) :=
  (mapOver_mapOver (φ := MonoidHom.id G) (ψ := MonoidHom.id G) (χ := MonoidHom.id G)
    (i := stageMap G N) (j := .id _) (k := stageMap G N) (f := .id X) (g := f) (l := f)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf (subset_refl _) hAB rfl
    (ContinuousMap.id_comp _) (ContinuousMap.comp_id _) (fun _ _ => rfl) hf hAB y).trans
  (mapOver_mapOver (φ := MonoidHom.id G) (ψ := MonoidHom.id G) (χ := MonoidHom.id G)
    (i := .id _) (j := stageMap G N) (k := stageMap G N) (f := f) (g := .id Y) (l := f)
    (fun _ _ => rfl) hf (fun _ _ => rfl) (fun _ _ => rfl) hAB (subset_refl _) rfl
    (ContinuousMap.comp_id _) (ContinuousMap.id_comp _) (fun _ _ => rfl) hf hAB y).symm

/-- **The restriction to a stage commutes with the connecting maps.** -/
theorem toStage_connecting [IsTopologicalGroup G] [ContinuousConstSMul G X] (N : ℕ)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (y : cohomology G A ∅ M n) :
    (toStage N (A : Set X) M (n + 1)).hom ((connecting hA M n).hom y) =
      (connectingOver (stage G N) hA M n).hom ((toStage N ∅ M n).hom y) :=
  (connectingOver_naturality hA hA (φ := MonoidHom.id G) (i := stageMap G N) (f := .id X)
    (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl _) y).symm

end Naturality

/-! ### The limit over the stages -/

variable (G) in
/-- **The limit of the groups of the stages** (Bredon, *Introduction to Compact Transformation
Groups*, p. 370): the families `(x_N)` of classes `x_N ∈ Ȟⁿ(E_N ×_G X, E_N ×_G A; M)` such that
`x_{N+1}` restricts to `x_N`. -/
def limitCohomology (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Submodule R (∀ N, stageCohomology G X N A M n) where
  carrier := {x | ∀ N, (stageRestrict N.le_succ A M n).hom (x (N + 1)) = x N}
  add_mem' hx hy N := (map_add _ _ _).trans (congrArg₂ _ (hx N) (hy N))
  zero_mem' _ := map_zero _
  smul_mem' r _ hx N := (map_smul _ r _).trans (congrArg _ (hx N))

/-- **The map to the limit**: the restrictions of a class of `Ȟⁿ_G(X, A; M)` to all stages. -/
def toLimit (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X A M n →ₗ[R] limitCohomology G A M n :=
  LinearMap.codRestrict _ (LinearMap.pi fun N => (toStage N A M n).hom) fun x _ =>
    stageRestrict_toStage _ x

@[simp] theorem toLimit_apply (x : cohomology G X A M n) (N : ℕ) :
    (toLimit A M n x).1 N = (toStage N A M n).hom x :=
  rfl

/-- **The equivariant groups are the limit of the groups of the stages** (Bredon, *Introduction to
Compact Transformation Groups*, p. 370): for every topological group `G`, every `G`-space `X` and
every closed invariant subset `A` the map
`Ȟⁿ(EG ×_G X, EG ×_G A; M) → lim_N Ȟⁿ(E_N ×_G X, E_N ×_G A; M)` is bijective. No
paracompactness is assumed. -/
theorem bijective_toLimit [IsTopologicalGroup G] [ContinuousSMul G X] (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) : Bijective (toLimit (G := G) (A : Set X) M n) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · exact (bijective_toStage (M := M) A hA n.lt_succ_self).1 (congrFun (congrArg Subtype.val h) _)
  · obtain ⟨y, hy⟩ := (bijective_toStage (M := M) A hA n.lt_succ_self).2 (x.1 (n + 1))
    refine ⟨y, Subtype.ext (funext fun N => ?_)⟩
    have up : ∀ k, (toStage (n + 1 + k) (A : Set X) M n).hom y = x.1 (n + 1 + k) := by
      intro k
      induction k with
      | zero => exact hy
      | succ k ih =>
        refine (bijective_stageRestrict (M := M) A hA (N := n + 1 + k) (by omega)
          (Nat.le_succ _)).1 ?_
        exact (stageRestrict_toStage (Nat.le_succ (n + 1 + k)) y).trans (ih.trans (x.2 _).symm)
    have down : ∀ k N, (toStage (N + k) (A : Set X) M n).hom y = x.1 (N + k) →
        (toStage N (A : Set X) M n).hom y = x.1 N := by
      intro k
      induction k with
      | zero => exact fun _ h => h
      | succ k ih =>
        refine fun N h => ih N ?_
        exact (stageRestrict_toStage (N + k).le_succ y).symm.trans
          ((congrArg _ h).trans (x.2 (N + k)))
    exact down (n + 1) N (by rw [Nat.add_comm N]; exact up N)

/-- **Equivariant Čech cohomology as the limit over the stages**, for a closed invariant subset. -/
def limitEquiv [IsTopologicalGroup G] [ContinuousSMul G X] (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X (A : Set X) M n ≃ₗ[R] limitCohomology G (A : Set X) M n :=
  LinearEquiv.ofBijective _ (bijective_toLimit A hA)

/-- **The limit is reached at the stages `N > n`**: the projection of the limit to
`Ȟⁿ(E_N ×_G X, E_N ×_G A; M)` is bijective for `n < N`. -/
theorem bijective_limit_eval [IsTopologicalGroup G] [ContinuousSMul G X] (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) {N : ℕ} (h : n < N) :
    Bijective fun x : limitCohomology G (A : Set X) M n => x.1 N :=
  (Bijective.of_comp_iff _ (bijective_toLimit (M := M) (n := n) A hA)).1 (bijective_toStage A hA h)

end TopComb.BorelCech
