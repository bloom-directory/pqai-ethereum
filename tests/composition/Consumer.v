From PQAI Require Import ArtifactBytes Constant.
From Specs Require Import LinkSpec.
Theorem own_ok : LinkSpec.own consumer_bytes.
Proof. split; [first [left; vm_compute; reflexivity | right; vm_compute; reflexivity] | exact constant_runs]. Qed.
