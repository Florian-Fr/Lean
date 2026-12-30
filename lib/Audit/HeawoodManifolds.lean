import TopComb.EquivariantDiagonal.Basic
import TopComb.EquivariantDiagonal.GradedComplex
import TopComb.EquivariantDiagonal.ChainHomotopy
import TopComb.EquivariantDiagonal.ManifoldCochains
import TopComb.EquivariantDiagonal.ManifoldEvaluation
import TopComb.EquivariantDiagonal.ManifoldClasses
import TopComb.EquivariantDiagonal.ManifoldComponents
import TopComb.EquivariantDiagonal.ManifoldConnected
import TopComb.EquivariantDiagonal.ManifoldDiscs
import TopComb.EquivariantDiagonal.ManifoldFixedPoint
import TopComb.EquivariantDiagonal.ManifoldDiagonal
import TopComb.EquivariantDiagonal.ManifoldCollar
import TopComb.EquivariantDiagonal.ShuffleSwap
import TopComb.EquivariantDiagonal.CrossProduct
import TopComb.EquivariantDiagonal.IntersectionNumber
import TopComb.EquivariantDiagonal.HomologicalEmbedding
import TopComb.EquivariantDiagonal.AlmostEmbedding
import TopComb.EquivariantDiagonal.ManifoldSingularComplex
import TopComb.EquivariantDiagonal.ManifoldEquivariantClass
import TopComb.EquivariantDiagonal.SimplicialSquare
import TopComb.EquivariantDiagonal.ManifoldSquare
import TopComb.EquivariantDiagonal.AcyclicObstruction
import TopComb.EquivariantDiagonal.DiagonalData
import TopComb.EquivariantDiagonal.ForbiddenMinors
import TopComb.EquivariantDiagonal.VanKampenGram
import TopComb.Heawood.ConicExact
import TopComb.Heawood.ConicRank
import TopComb.Heawood.ConicForm
import TopComb.Heawood.ConicParity
import TopComb.Heawood.VanKampen.JoinParity
import TopComb.Heawood.VanKampen.Join
import TopComb.Heawood.VanKampen.JoinBound
import TopComb.Heawood.ConicEmbedding
import TopComb.Heawood.RadonChains
import TopComb.Heawood.RadonClosure
import TopComb.Heawood.SkeletonComplexes
import TopComb.Heawood.SkeletonNumbers
import TopComb.Heawood.SkeletonBounds
import TopComb.Heawood.RadonNumbers
import TopComb.Heawood.RandomCones
import TopComb.Heawood.RandomConic
import TopComb.Heawood.RandomManifold
import TopComb.Heawood.SkeletonManifold
import TopComb.Heawood.VanKampen.ContinuousMaps
import TopComb.Heawood.VanKampen.CycleForm
import TopComb.Heawood.VanKampen.JoinBoundary
import TopComb.Heawood.VanKampen.Embeddings

/-! Main statements on embeddings of complexes in manifolds (Heawood-type bounds, the
equivariant class of the diagonal, the van Kampen obstruction) and their axioms. -/

/--
info: 'TopComb.EquivariantDiagonal.InvolutiveComplex.Hom.pullback_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.InvolutiveComplex.Hom.pullback_comp

/--
info: 'TopComb.EquivariantDiagonal.InvolutiveComplex.Hom.pullback_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.InvolutiveComplex.Hom.pullback_add

/--
info: 'TopComb.EquivariantDiagonal.InvolutiveComplex.pullback_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.InvolutiveComplex.pullback_eq_of_homotopy

/--
info: 'TopComb.EquivariantDiagonal.square_pullback_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.square_pullback_eq_of_homotopy

/--
info: 'TopComb.EquivariantDiagonal.GradedComplex.exists_nullHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.GradedComplex.exists_nullHomotopy

/--
info: 'TopComb.EquivariantDiagonal.shuffleChain_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.shuffleChain_swap

/--
info: 'TopComb.EquivariantDiagonal.push_swap_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.push_swap_cross

/--
info: 'TopComb.EquivariantDiagonal.bd_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.bd_cross

/--
info: 'TopComb.EquivariantDiagonal.ev_cross_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.ev_cross_self

/--
info: 'TopComb.EquivariantDiagonal.ev_cross_eq_of_cob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.ev_cross_eq_of_cob

/--
info: 'TopComb.EquivariantDiagonal.intersectionForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.intersectionForm_eq

/--
info: 'TopComb.EquivariantDiagonal.pairValue_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.pairValue_boundary

/--
info: 'TopComb.EquivariantDiagonal.diagonalFunctional_deleted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.diagonalFunctional_deleted

/--
info: 'TopComb.EquivariantDiagonal.diagonalFunctional_deleted_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.diagonalFunctional_deleted_of_embedding

/--
info: 'TopComb.EquivariantDiagonal.tPow_eq_zero_of_almostEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.tPow_eq_zero_of_almostEmbedding

/--
info: 'TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero

/--
info: 'TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_tPow_ne_zero_of_boundary

/--
info: 'TopComb.EquivariantDiagonal.vanKampen_eq_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.vanKampen_eq_gram

/--
info: 'TopComb.EquivariantDiagonal.exists_homotopy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.exists_homotopy_iff

/--
info: 'TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_homology

/--
info: 'TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_connected

/--
info: 'TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding

/--
info: 'TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_boundary

/--
info: 'TopComb.EquivariantDiagonal.isGreatest_card_triplesJoinSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.isGreatest_card_triplesJoinSimplex

/--
info: 'TopComb.Heawood.VanKampen.join_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_parity

/--
info: 'TopComb.Heawood.VanKampen.octahedral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.octahedral

/--
info: 'TopComb.Heawood.VanKampen.octahedral_of_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.octahedral_of_manifold

/--
info: 'TopComb.Heawood.VanKampen.join_bound_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_cardinal

/--
info: 'TopComb.Heawood.VanKampen.join_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound

/--
info: 'TopComb.Heawood.VanKampen.join_bound_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_large

/--
info: 'TopComb.Heawood.VanKampen.one_le_of_join' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.one_le_of_join

/--
info: 'TopComb.Heawood.VanKampen.exists_join_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.exists_join_bound

/--
info: 'TopComb.Heawood.VanKampen.join_bound_cardinal_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_cardinal_of_boundary

/--
info: 'TopComb.Heawood.VanKampen.join_bound_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_of_boundary

/--
info: 'TopComb.Heawood.VanKampen.one_le_of_join_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.one_le_of_join_of_boundary

/--
info: 'TopComb.Heawood.VanKampen.cycleForm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_eq_zero

/--
info: 'TopComb.Heawood.VanKampen.cycleForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_comm

/--
info: 'TopComb.Heawood.VanKampen.rank_cycleForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.rank_cycleForm_le

/--
info: 'TopComb.Heawood.VanKampen.cycleForm_boundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_boundary_eq_zero

/--
info: 'TopComb.Heawood.VanKampen.cycleForm_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.cycleForm_parity

/--
info: 'TopComb.Heawood.VanKampen.exists_isHomologicalAlmostEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.exists_isHomologicalAlmostEmbedding

/--
info: 'TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.join_bound_of_almostEmbedding

/--
info: 'TopComb.Heawood.VanKampen.not_isAlmostEmbedding_triplesJoinSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.VanKampen.not_isAlmostEmbedding_triplesJoinSimplex

/--
info: 'TopComb.EquivariantDiagonal.subsingleton_relHom_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.subsingleton_relHom_offDiag

/--
info: 'TopComb.EquivariantDiagonal.acyclic_offDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.acyclic_offDiag

/--
info: 'TopComb.EquivariantDiagonal.exists_isDiagonalCocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.exists_isDiagonalCocycle

/--
info: 'TopComb.EquivariantDiagonal.IsDiagonalCocycle.cob_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.IsDiagonalCocycle.cob_add

/--
info: 'TopComb.EquivariantDiagonal.IsDiagonalCocycle.cob_add_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.IsDiagonalCocycle.cob_add_swap

/--
info: 'TopComb.EquivariantDiagonal.IsDiagonalCocycle.exists_isEquivCocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.IsDiagonalCocycle.exists_isEquivCocycle

/--
info: 'TopComb.EquivariantDiagonal.IsEquivCocycle.apply_diagonal_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.IsEquivCocycle.apply_diagonal_eq_one

/--
info: 'TopComb.EquivariantDiagonal.exists_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.exists_disc

/--
info: 'TopComb.EquivariantDiagonal.existsUnique_diagonalClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.existsUnique_diagonalClass

/--
info: 'TopComb.EquivariantDiagonal.exists_equivariantDiagonalClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.exists_equivariantDiagonalClass

/--
info: 'TopComb.EquivariantDiagonal.forget_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.forget_injective

/--
info: 'TopComb.EquivariantDiagonal.pointClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.pointClass_ne_zero

/--
info: 'TopComb.EquivariantDiagonal.eq_smul_pointClass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.eq_smul_pointClass

/--
info: 'TopComb.EquivariantDiagonal.nonempty_chartedSpace_withCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.nonempty_chartedSpace_withCollar

/--
info: 'TopComb.EquivariantDiagonal.isClosedEmbedding_collarIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.isClosedEmbedding_collarIncl

/--
info: 'TopComb.EquivariantDiagonal.collarEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.collarEquiv

/--
info: 'TopComb.EquivariantDiagonal.collarHomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.collarHomology

/--
info: 'TopComb.EquivariantDiagonal.exists_isEquivCocycle_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantDiagonal.exists_isEquivCocycle_of_boundary

/--
info: 'TopComb.Heawood.double_complex_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.double_complex_fill

/--
info: 'TopComb.Heawood.subsingleton_redHom_of_weaklyConic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.subsingleton_redHom_of_weaklyConic

/--
info: 'TopComb.Heawood.rank_conicForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_conicForm

/--
info: 'TopComb.Heawood.rank_conicForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.rank_conicForm_self

/--
info: 'TopComb.Heawood.exists_isHomologicalEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_isHomologicalEmbedding

/--
info: 'TopComb.Heawood.iInter_nonempty_of_radon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.iInter_nonempty_of_radon

/--
info: 'TopComb.Heawood.skeleton_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.skeleton_bounds

/--
info: 'TopComb.Heawood.radon_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.radon_bounds

/--
info: 'TopComb.Heawood.joinBounds_of_manifold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.joinBounds_of_manifold

/--
info: 'TopComb.Heawood.exists_skeleton_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_skeleton_bounds

/--
info: 'TopComb.Heawood.exists_radon_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_radon_bounds

/--
info: 'TopComb.Heawood.exists_radon_bounds_homology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_radon_bounds_homology

/--
info: 'TopComb.Heawood.setBernoulli_real_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.setBernoulli_real_card_le

/--
info: 'TopComb.Heawood.random_clique_conic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_clique_conic

/--
info: 'TopComb.Heawood.random_linialMeshulam_conic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_linialMeshulam_conic

/--
info: 'TopComb.Heawood.HasConicCompletion.rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.HasConicCompletion.rank

/--
info: 'TopComb.Heawood.isIntersectionForm_imageForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.isIntersectionForm_imageForm

/--
info: 'TopComb.Heawood.finrank_range_imageForm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.finrank_range_imageForm_le

/--
info: 'TopComb.Heawood.conic_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.conic_embedding_bound

/--
info: 'TopComb.Heawood.exists_conic_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.exists_conic_embedding_bound

/--
info: 'TopComb.Heawood.random_clique_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_clique_embedding_bound

/--
info: 'TopComb.Heawood.random_linialMeshulam_embedding_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.random_linialMeshulam_embedding_bound

/--
info: 'TopComb.Heawood.degreeExact_of_weaklyConic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.degreeExact_of_weaklyConic

/--
info: 'TopComb.Heawood.degreeExact_deletion_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.degreeExact_deletion_link

/--
info: 'TopComb.Heawood.conic_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.conic_link

/--
info: 'TopComb.Heawood.overlap_lift_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.overlap_lift_link

/--
info: 'TopComb.Heawood.cycleForm_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.cycleForm_rank

/--
info: 'TopComb.Heawood.IsFacePairing.eval_splittings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Heawood.IsFacePairing.eval_splittings

/--
info: 'TopComb.ExteriorRank.Conic.weaklyConic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorRank.Conic.weaklyConic
