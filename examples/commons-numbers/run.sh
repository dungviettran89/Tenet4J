#!/bin/sh
# Clones Apache Commons Numbers, adds the contracts and proves them.
# First install Tenet4J: run `mvn install` in the root of this repository.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
folder=${1:-"$here/target/commons-numbers"}
if [ ! -d "$folder" ]; then
  git clone https://github.com/apache/commons-numbers.git "$folder"
  git -C "$folder" checkout --quiet 73b603d2c2e0a421a87d1ba085d62674889f87c7
  git -C "$folder" apply "$here/contracts.patch"
fi
cd "$folder"
mvn -B -ntp -pl commons-numbers-core process-classes -Dtenet4j.verify
