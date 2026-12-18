#!/usr/bin/env bash
set -euo pipefail
[[ "$#" == 0 && $(uname -s) == Linux ]]
unset COMPARATOR_BWRAP
[[ $(realpath "$(command -v bwrap)") == /usr/bin/bwrap ]]
/usr/bin/bwrap --version
sha256sum /usr/bin/bwrap
echo "Testing network, mount, user and PID namespace isolation."
env -i /usr/bin/bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /run/user \
 --tmpfs /tmp --dir /tmp/home --dev /dev --proc /proc --clearenv \
 --tmpfs /run --tmpfs /var --setenv HOME /tmp/home --unshare-all \
 --die-with-parent --new-session --chdir /tmp -- /bin/sh -eu -c '
   test "$(readlink /proc/self/ns/net)" != "$1"
   test "$(readlink /proc/self/ns/mnt)" != "$2"
   test "$(readlink /proc/self/ns/pid)" != "$3"
   test "$(readlink /proc/self/ns/user)" != "$4"
   test -z "$(tail -n +3 /proc/net/dev | cut -d: -f1 | tr -d " " | grep -vx lo || true)"
   grep -q " / [^ ]* ro[, ]" /proc/self/mounts
   test "$HOME" = /tmp/home
   test -d /tmp/home
   test -z "$(ls -A /home)"
   test -z "$(ls -A /root)"
   for name in net mnt pid user; do readlink "/proc/self/ns/$name"; done
   cat /proc/net/dev
   echo "PASS Bubblewrap namespace and filesystem preflight."
 ' sh "$(readlink /proc/self/ns/net)" "$(readlink /proc/self/ns/mnt)" "$(readlink /proc/self/ns/pid)" "$(readlink /proc/self/ns/user)"
