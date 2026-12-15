From PQAI Require Import ArtifactBytes Constant.
From Specs Require Import LinkSpec. From Specs Require ProviderSpec.
Theorem value_ok : ProviderSpec.provide provider_bytes.
Proof. split; [vm_compute; reflexivity | exact constant_runs]. Qed.
