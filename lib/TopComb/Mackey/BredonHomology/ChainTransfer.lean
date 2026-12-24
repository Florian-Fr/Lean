module

public import TopComb.Mackey.BredonHomology.ProductSimplices

/-!
# The transfer on Bredon chains

For a map `p : S → T` of finite `G`-sets and a Mackey functor `M`, the transfer
`p^! : C_n(T × X, T × A; M) → C_n(S × X, S × A; M)` of T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, II (9.6), pp. 163–164: it sends the class `α ⊗ m` with `α = (a, γ)`,
`a : V → T`, `γ : V → Sing_n X`, `m ∈ M(V)` to `(β, γ F) ⊗ F^* m` for the pullback `U` of `a` and
`p` with the projections `F : U → V` and `β : U → S`.

The value does not depend on the choice of the pullback (`MackeyFunctor.chainTransfer_class`), the
transfer is natural in the pair, contravariantly functorial in the finite `G`-set, compatible with
the boundary, and together with the maps induced by `p × id` it satisfies the axioms of a Mackey
functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair FinGSet

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T U V W : Action FintypeCat.{u} G}
  {P Q : GSpacePair G} {n : ℕ}

/-- `H^* F^* = (F H)^*` for generators, in the form used for isomorphic pullbacks. -/
theorem prodClass_pull_iso {U' : Action FintypeCat.{u} G} (e : U' ≅ U) (F : U ⟶ V) (β : U ⟶ S)
    (γ : V.V →[G] P.Simplex n) (m : M.obj V) :
    M.prodClass (e.hom ≫ β) (γ.comp (BurnsideCat.toHom (e.hom ≫ F))) (M.pull (e.hom ≫ F) m) =
      M.prodClass β (γ.comp (BurnsideCat.toHom F)) (M.pull F m) := by
  refine (M.prodClass_push e.hom β (γ.comp (BurnsideCat.toHom F)) _).trans ?_
  rw [M.pull_comp_apply, M.push_pull_of_isIso]

/-- The class `(β, γ F) ⊗ F^* m` depends only on the maps `a` and `p` of which `(F, β)` is a
pullback. -/
theorem prodClass_pull_eq {U' : Action FintypeCat.{u} G} {a : V ⟶ T} {p : S ⟶ T}
    {F : U ⟶ V} {β : U ⟶ S} (h : IsPullback F β a p) {F' : U' ⟶ V} {β' : U' ⟶ S}
    (h' : IsPullback F' β' a p) (γ : V.V →[G] P.Simplex n) (m : M.obj V) :
    M.prodClass β' (γ.comp (BurnsideCat.toHom F')) (M.pull F' m) =
      M.prodClass β (γ.comp (BurnsideCat.toHom F)) (M.pull F m) := by
  have hF : (h'.isoIsPullback _ _ h).hom ≫ F = F' := h'.isoIsPullback_hom_fst _ _ h
  have hβ : (h'.isoIsPullback _ _ h).hom ≫ β = β' := h'.isoIsPullback_hom_snd _ _ h
  rw [← M.prodClass_pull_iso (h'.isoIsPullback _ _ h) F β γ m, hF, hβ]

/-- The value of the transfer on the generators over `(a, γ)`. -/
def transferValue (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) (V : Action FintypeCat.{u} G)
    (a : V ⟶ T) (γ : V.V →[G] P.Simplex n) :
    M.obj V →+ (M.bredonChains.obj (prodObj S P)).X n :=
  (M.prodClass (pullback.snd a p) (γ.comp (BurnsideCat.toHom (pullback.fst a p)))).comp
    (M.pull (pullback.fst a p))

theorem transferValue_of_isPullback {a : V ⟶ T} {p : S ⟶ T} {F : U ⟶ V} {β : U ⟶ S}
    (h : IsPullback F β a p) (γ : V.V →[G] P.Simplex n) (m : M.obj V) :
    M.transferValue p P n V a γ m =
      M.prodClass β (γ.comp (BurnsideCat.toHom F)) (M.pull F m) :=
  M.prodClass_pull_eq h (IsPullback.of_hasPullback a p) γ m

theorem transferValue_eq_zero (p : S ⟶ T) (V : Action FintypeCat.{u} G) (a : V ⟶ T)
    (γ : V.V →[G] P.Simplex n) (h : ∀ v, γ v ∈ P.simplexSub n) :
    M.transferValue p P n V a γ = 0 := by
  rw [transferValue, M.prodClass_eq_zero _
    (γ := γ.comp (BurnsideCat.toHom (pullback.fst a p))) fun u => h _, AddMonoidHom.zero_comp]

/-- The Mackey axiom makes the values of the transfer compatible with the relations of the tensor
product. -/
theorem transferValue_balanced (p : S ⟶ T) (f : W ⟶ V) (a : V ⟶ T)
    (γ : V.V →[G] P.Simplex n) (m : M.obj W) :
    M.transferValue p P n W (f ≫ a) (γ.comp (BurnsideCat.toHom f)) m =
      M.transferValue p P n V a γ (M.push f m) := by
  have h := IsPullback.of_hasPullback a p
  have h' := IsPullback.of_hasPullback f (pullback.fst a p)
  rw [M.transferValue_of_isPullback h, M.transferValue_of_isPullback (h'.paste_vert h)]
  have hw : γ.comp (BurnsideCat.toHom (pullback.fst f (pullback.fst a p) ≫ f)) =
      γ.comp (BurnsideCat.toHom (pullback.snd f (pullback.fst a p) ≫ pullback.fst a p)) := by
    rw [pullback.condition]
  refine (congrArg (fun δ => M.prodClass _ δ _) hw).trans ?_
  refine (M.prodClass_push (pullback.snd f (pullback.fst a p)) (pullback.snd a p)
    (γ.comp (BurnsideCat.toHom (pullback.fst a p))) _).trans ?_
  exact congrArg _ (DFunLike.congr_fun (M.mackey h'.flip) m)

/-- **The transfer `p^! : C_n(T × X, T × A; M) → C_n(S × X, S × A; M)`** of a map `p : S → T` of
finite `G`-sets (tom Dieck, *Transformation Groups*, II (9.6), p. 164). -/
def chainTransfer (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (M.bredonChains.obj (prodObj T P)).X n →+ (M.bredonChains.obj (prodObj S P)).X n :=
  M.prodClassLift (M.transferValue p P n) (M.transferValue_eq_zero p) (M.transferValue_balanced p)

/-- **The formula for the transfer**: `p^!(α ⊗ m) = β ⊗ F^* m` with `β = (β₁, γ F)`, for each
pullback square with sides `F : U → V`, `β₁ : U → S` over `a : V → T`, `p : S → T`. -/
theorem chainTransfer_class {a : V ⟶ T} {p : S ⟶ T} {F : U ⟶ V} {β : U ⟶ S}
    (h : IsPullback F β a p) (γ : V.V →[G] P.Simplex n) (m : M.obj V) :
    M.chainTransfer p P n (M.prodClass a γ m) =
      M.prodClass β (γ.comp (BurnsideCat.toHom F)) (M.pull F m) :=
  (M.prodClassLift_class _ (M.transferValue_eq_zero p) (M.transferValue_balanced p) a γ m).trans
    (M.transferValue_of_isPullback h γ m)

theorem chainTransfer_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) (n : ℕ) :
    M.chainTransfer (𝟙 S) P n = AddMonoidHom.id _ :=
  M.prodClass_hom_ext fun V a γ m => by
    rw [M.chainTransfer_class (IsPullback.of_horiz_isIso ⟨by simp⟩ :
      IsPullback (𝟙 V) a a (𝟙 S)), M.pull_id_apply]
    rfl

theorem chainTransfer_comp (p : S ⟶ T) (q : T ⟶ U) (P : GSpacePair G) (n : ℕ) :
    M.chainTransfer (p ≫ q) P n = (M.chainTransfer p P n).comp (M.chainTransfer q P n) :=
  M.prodClass_hom_ext fun V a γ m => by
    have h := IsPullback.of_hasPullback a q
    have h' := IsPullback.of_hasPullback (pullback.snd a q) p
    rw [AddMonoidHom.comp_apply, M.chainTransfer_class h, M.chainTransfer_class h',
      M.chainTransfer_class (h'.paste_horiz h), M.pull_comp_apply]
    rfl

/-- The transfer is natural in the pair of `G`-spaces. -/
theorem chainTransfer_natural (p : S ⟶ T) (h : P ⟶ Q) (n : ℕ)
    (x : (M.bredonChains.obj (prodObj T P)).X n) :
    M.chainTransfer p Q n ((M.bredonChains.map (prodMap (𝟙 T) h)).f n x) =
      (M.bredonChains.map (prodMap (𝟙 S) h)).f n (M.chainTransfer p P n x) :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := (M.chainTransfer p Q n).comp
      ((M.bredonChains.map (prodMap (𝟙 T) h)).f n).hom.toAddMonoidHom)
    (ψ := ((M.bredonChains.map (prodMap (𝟙 S) h)).f n).hom.toAddMonoidHom.comp
      (M.chainTransfer p P n)) fun V a γ m => by
      have hp := IsPullback.of_hasPullback a p
      refine (congrArg (M.chainTransfer p Q n) (M.prodClass_mapPair (𝟙 T) h a γ m)).trans ?_
      refine Eq.trans ?_ (congrArg ((M.bredonChains.map (prodMap (𝟙 S) h)).f n)
        (M.chainTransfer_class hp γ m)).symm
      refine Eq.trans ?_ (M.prodClass_mapPair (𝟙 S) h _ _ _).symm
      rw [Category.comp_id, Category.comp_id, M.chainTransfer_class hp]
      rfl) x

/-- The transfer commutes with the boundary. -/
theorem chainTransfer_d (p : S ⟶ T) (P : GSpacePair G) (n : ℕ)
    (x : (M.bredonChains.obj (prodObj T P)).X (n + 1)) :
    (M.bredonChains.obj (prodObj S P)).d (n + 1) n (M.chainTransfer p P (n + 1) x) =
      M.chainTransfer p P n ((M.bredonChains.obj (prodObj T P)).d (n + 1) n x) :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := ((M.bredonChains.obj (prodObj S P)).d (n + 1) n).hom.toAddMonoidHom.comp
      (M.chainTransfer p P (n + 1)))
    (ψ := (M.chainTransfer p P n).comp
      ((M.bredonChains.obj (prodObj T P)).d (n + 1) n).hom.toAddMonoidHom) fun V a γ m => by
      have hp := IsPullback.of_hasPullback a p
      refine (congrArg ((M.bredonChains.obj (prodObj S P)).d (n + 1) n)
        (M.chainTransfer_class hp γ m)).trans ((M.prodClass_d _ _ _).trans ?_)
      refine Eq.trans ?_ (congrArg (M.chainTransfer p P n) (M.prodClass_d a γ m)).symm
      refine Eq.trans ?_ (map_sum (M.chainTransfer p P n) _ _).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (map_zsmul (M.chainTransfer p P n) _ _).symm
      rw [M.chainTransfer_class hp]
      rfl) x

/-- **The Mackey axiom on chains**: `F_* H^! = h^! f_*` for a pullback square. -/
theorem chainTransfer_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) (n : ℕ)
    (x : (M.bredonChains.obj (prodObj T P)).X n) :
    (M.bredonChains.map (prodMap F (𝟙 P))).f n (M.chainTransfer H P n x) =
      M.chainTransfer h P n ((M.bredonChains.map (prodMap f (𝟙 P))).f n x) :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := ((M.bredonChains.map (prodMap F (𝟙 P))).f n).hom.toAddMonoidHom.comp
      (M.chainTransfer H P n))
    (ψ := (M.chainTransfer h P n).comp
      ((M.bredonChains.map (prodMap f (𝟙 P))).f n).hom.toAddMonoidHom) fun Z a γ m => by
      have hq := IsPullback.of_hasPullback a H
      refine (congrArg ((M.bredonChains.map (prodMap F (𝟙 P))).f n)
        (M.chainTransfer_class hq γ m)).trans ((M.prodClass_mapPair _ _ _ _ _).trans ?_)
      refine Eq.trans ?_ (congrArg (M.chainTransfer h P n)
        (M.prodClass_mapPair f (𝟙 P) a γ m)).symm
      exact (M.chainTransfer_class (hq.paste_vert hp.flip) ((simplexMap (𝟙 P) n).comp γ) m).symm)
      x

/-- `i^! i_* = id` for an injective map `i`. -/
theorem chainTransfer_map_of_mono (i : S ⟶ T) [Mono i] (P : GSpacePair G) (n : ℕ)
    (x : (M.bredonChains.obj (prodObj S P)).X n) :
    M.chainTransfer i P n ((M.bredonChains.map (prodMap i (𝟙 P))).f n x) = x := by
  rw [← M.chainTransfer_mackey (IsKernelPair.id_of_mono i), M.chainTransfer_id]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (M.bredonChains.map_id (prodObj S P)) n) x

/-- The chain groups of an empty product vanish. -/
theorem prodClass_of_isEmpty [IsEmpty S.V] (x : (M.bredonChains.obj (prodObj S P)).X n) :
    x = 0 :=
  DFunLike.congr_fun (M.prodClass_hom_ext (φ := AddMonoidHom.id _) (ψ := 0) fun V a γ m => by
    have : IsEmpty V.V := ⟨fun v => isEmptyElim (BurnsideCat.toHom a v)⟩
    have := M.subsingleton_of_isEmpty V
    rw [Subsingleton.elim m 0, map_zero, map_zero, map_zero]) x

/-- `j^! i_* = 0` for maps with disjoint images. -/
theorem chainTransfer_map_of_disjoint (i : S ⟶ V) (j : T ⟶ V)
    (hij : ∀ s t, BurnsideCat.toHom i s ≠ BurnsideCat.toHom j t) (P : GSpacePair G) (n : ℕ)
    (x : (M.bredonChains.obj (prodObj S P)).X n) :
    M.chainTransfer j P n ((M.bredonChains.map (prodMap i (𝟙 P))).f n x) = 0 := by
  have hp := IsPullback.of_hasPullback j i
  have : IsEmpty (pullback j i).V :=
    ⟨fun z => hij _ _ ((isPullback_iff_concrete hp).1 z).symm⟩
  rw [← M.chainTransfer_mackey hp, M.prodClass_of_isEmpty (M.chainTransfer _ P n x), map_zero]

/-- A decomposition of `V` by `i` and `j` induces a decomposition of each finite `G`-set `Z` over
`V`, and the corresponding decomposition of the elements of `M(Z)`. -/
theorem eq_push_pull_pullback_add (i : S ⟶ V) (j : T ⟶ V)
    (hi : Function.Injective (BurnsideCat.toHom i)) (hj : Function.Injective (BurnsideCat.toHom j))
    (hc : IsCompl (Set.range (BurnsideCat.toHom i)) (Set.range (BurnsideCat.toHom j)))
    {Z : Action FintypeCat.{u} G} (a : Z ⟶ V) (m : M.obj Z) :
    m = M.push (pullback.fst a i) (M.pull (pullback.fst a i) m) +
      M.push (pullback.fst a j) (M.pull (pullback.fst a j) m) := by
  have h1 := isPullback_iff_concrete (IsPullback.of_hasPullback a i)
  have h2 := isPullback_iff_concrete (IsPullback.of_hasPullback a j)
  refine M.eq_push_pull_add_push_pull _ _ ?_ ?_ ⟨?_, ?_⟩ m
  · exact fun z z' hz => h1.2.1 z z' hz (hi ((h1.1 z).symm.trans
      ((congrArg _ hz).trans (h1.1 z'))))
  · exact fun z z' hz => h2.2.1 z z' hz (hj ((h2.1 z).symm.trans
      ((congrArg _ hz).trans (h2.1 z'))))
  · rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ hz
    exact Set.disjoint_iff_forall_ne.1 hc.disjoint ⟨_, (h1.1 z).symm⟩ ⟨_, (h2.1 z').symm⟩
      (congrArg (BurnsideCat.toHom a) hz)
  · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
    intro v
    have hv : BurnsideCat.toHom a v ∈ Set.range (BurnsideCat.toHom i) ∪
        Set.range (BurnsideCat.toHom j) := by
      have := hc.codisjoint.eq_top
      exact this ▸ Set.mem_univ _
    rcases hv with ⟨s, hs⟩ | ⟨s, hs⟩
    · obtain ⟨z, hz, -⟩ := h1.2.2 v s hs.symm
      exact Or.inl ⟨z, hz⟩
    · obtain ⟨z, hz, -⟩ := h2.2.2 v s hs.symm
      exact Or.inr ⟨z, hz⟩

/-- `i_* i^! + j_* j^! = id` for a decomposition of a finite `G`-set by `i` and `j`. -/
theorem map_chainTransfer_add (i : S ⟶ V) (j : T ⟶ V)
    (hi : Function.Injective (BurnsideCat.toHom i)) (hj : Function.Injective (BurnsideCat.toHom j))
    (hc : IsCompl (Set.range (BurnsideCat.toHom i)) (Set.range (BurnsideCat.toHom j)))
    (P : GSpacePair G) (n : ℕ) (x : (M.bredonChains.obj (prodObj V P)).X n) :
    (M.bredonChains.map (prodMap i (𝟙 P))).f n (M.chainTransfer i P n x) +
      (M.bredonChains.map (prodMap j (𝟙 P))).f n (M.chainTransfer j P n x) = x :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := ((M.bredonChains.map (prodMap i (𝟙 P))).f n).hom.toAddMonoidHom.comp
        (M.chainTransfer i P n) +
      ((M.bredonChains.map (prodMap j (𝟙 P))).f n).hom.toAddMonoidHom.comp
        (M.chainTransfer j P n)) (ψ := AddMonoidHom.id _) fun Z a γ m => by
      have key : ∀ {S' : Action FintypeCat.{u} G} (k : S' ⟶ V),
          (M.bredonChains.map (prodMap k (𝟙 P))).f n (M.chainTransfer k P n
            (M.prodClass a γ m)) = M.prodClass a γ
              (M.push (pullback.fst a k) (M.pull (pullback.fst a k) m)) := fun k => by
        have hq := IsPullback.of_hasPullback a k
        refine (congrArg ((M.bredonChains.map (prodMap k (𝟙 P))).f n)
          (M.chainTransfer_class hq γ m)).trans ((M.prodClass_mapPair _ _ _ _ _).trans ?_)
        rw [← hq.w]
        exact M.prodClass_push _ _ _ _
      refine (congrArg₂ (· + ·) (key i) (key j)).trans ((map_add _ _ _).symm.trans
        (congrArg (M.prodClass a γ) ?_))
      exact (M.eq_push_pull_pullback_add i j hi hj hc a m).symm) x

end MackeyFunctor

end TopComb
