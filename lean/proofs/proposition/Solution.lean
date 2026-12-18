-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.SpectralBounds.GuoZhangLaplacianGapRefutation

open Matrix SimpleGraph Configuration
open D5.S3.Combinatorics.Graph.SpectralBounds

private theorem guoZhangLaplacianMean_eq_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    guoZhangLaplacianMean G = (2 * (G.edgeFinset.card : ℝ)) / Fintype.card V := by
  unfold guoZhangLaplacianMean Matrix.trace
  simp only [Matrix.diag_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  unfold wishpool_target_prop at hTarget
  apply GuoZhangLaplacianGapRefutation.result
  unfold GuoZhangLaplacianGapRefutation.claim
  intro P L V instMem instDecMem instFinP instFinL instEqP instEqL instPlane instFinV instEqV
    G instDecG
  try dsimp only
  intro _hI hG _hBipI _hBipG hVertexCount hEdgeCount a b ha hb
  let I := guoZhangIncidenceGraph (P := P) (L := L)
  have hSize : 3 ≤ Fintype.card V := by
    rw [← hVertexCount, Fintype.card_sum, ProjectivePlane.card_points P L,
      ProjectivePlane.card_lines P L]
    have hOrder := ProjectivePlane.one_lt_order P L
    omega
  have hEdges : I.edgeFinset.card = G.edgeFinset.card := by
    with_unfolding_all exact hEdgeCount
  have hMean : guoZhangLaplacianMean I = guoZhangLaplacianMean G := by
    rw [guoZhangLaplacianMean_eq_edgeCount I, guoZhangLaplacianMean_eq_edgeCount G,
      hEdges, hVertexCount]
  have hGapI : guoZhangHasLaplacianGap I a := by
    with_unfolding_all exact ha
  have hGapG : guoZhangHasLaplacianGap G b := by
    with_unfolding_all exact hb
  exact @hTarget P L V instMem instDecMem instFinP instFinL instEqP instEqL instPlane
    instFinV instEqV G instDecG hG hSize hMean a b hGapI hGapG
